#!/usr/bin/env python3
"""Audit that every wait in the client crate has a limit (futurelock, hangs).

A future that waits on something that may never answer (a store that went
silent, a lock another future holds in a task that does not poll it, a
credentials endpoint that took the request) never finishes. Issues #3, #8,
#12, #17, #19, #32 and #33 were waits of that kind. This script looks at
every `.await` in the non-test code of crates/lock-client/src, not only at
the ones that look like locks or channels, and requires each to be bounded
in a way it can see:

- **by a limit in the code**: the await is of, or inside, a `timeout(..)`
  call; or it is a sleep (`sleep`, `sleep_until`, `yield_now`), bounded by
  its argument; or it is a request on the store's connection slot
  (`.with_conn(..)`), whose limit is a required `Duration`;
- **by its callee**: it awaits an async function of the crate all of whose
  own awaits are bounded (computed to a fixed point);
- **by its callers**: it is inside an async function that is only ever
  called, and awaited, in a bounded position;
- **by a note**, for the waits the rules above cannot see, on the same line
  or in the three lines above, with a reason:

      // await-audit: bounded: <the limit, and why it covers every path>
      // await-audit: task: <the spawned task it waits on, and why that
      //                     task is always polled and ends>
      // await-audit: local: <why nothing else can hold the resource>
      // await-audit: setup: <one-time setup the application calls, not
      //                      a request the client makes>

Every other await fails the audit. The notes are counted, so a change that
adds one shows in the output.

Run from anywhere: scripts/audit-awaits.py [--root DIR] [-v]. Exit status 1
if any await is unbounded. scripts/audit-awaits.py --self-test checks the
scanner itself.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys

NOTE = re.compile(r"//\s*await-audit:\s*(bounded|task|local|setup)\s*:\s*\S")
LOOKBACK = 3
# Files compiled only into tests (included with #[cfg(test)] from dsql.rs).
TEST_FILES = {"dsql_fake_pg.rs", "dsql_contract.rs", "dsql_fenced_labels.rs"}
SLEEPS = re.compile(r"\b(sleep|sleep_until|yield_now)\s*\(")
LIMIT_CALLS = re.compile(r"\b(timeout|with_conn)\s*\($")
CALL = re.compile(r"(?:\bself\.|\bSelf::|\b)(\w+)\s*\(")


def non_test_text(text):
    """The source before the first `#[cfg(test)]` that opens a `mod`, with
    comments kept (the notes are comments)."""
    lines = text.split("\n")
    for i, line in enumerate(lines):
        if line.strip() == "#[cfg(test)]":
            nxt = next((l.strip() for l in lines[i + 1 :] if l.strip()), "")
            if nxt.startswith("mod ") or nxt.startswith("pub mod "):
                return "\n".join(lines[:i])
    return text


def strip_comments(text):
    """The code with comments and string contents blanked, same length."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            for k in range(i + 1, min(j, n)):
                if out[k] != "\n":
                    out[k] = " "
            i = j + 1
        else:
            i += 1
    return "".join(out)


def enclosing_calls(code, pos):
    """Names of the calls whose argument lists enclose `pos`."""
    names, depth = [], 0
    i = pos - 1
    while i >= 0:
        c = code[i]
        if c in ")]}":
            depth += 1
        elif c in "([{":
            if depth == 0:
                if c == "(":
                    m = re.search(r"(\w+)\s*$", code[:i])
                    if m:
                        names.append(m.group(1))
            else:
                depth -= 1
        i -= 1
    return names


def statement_before(code, pos):
    """The expression the `.await` at `pos` applies to: back to the start of
    its statement or match arm."""
    depth = 0
    i = pos - 1
    while i >= 0:
        c = code[i]
        if c in ")]}":
            depth += 1
        elif c in "([{":
            if depth == 0:
                break
            depth -= 1
        elif depth == 0 and (c == ";" or code.startswith("=>", i)):
            break
        i -= 1
    return code[i + 1 : pos]


def functions(code):
    """(name, is_async, body start, body end) of every fn, by brace matching."""
    out = []
    for m in re.finditer(r"\b(async\s+)?fn\s+(\w+)", code):
        j = code.find("{", m.end())
        semi = code.find(";", m.end())
        if j < 0 or (0 <= semi < j):
            continue
        depth, k = 0, j
        while k < len(code):
            if code[k] == "{":
                depth += 1
            elif code[k] == "}":
                depth -= 1
                if depth == 0:
                    break
            k += 1
        out.append((m.group(2), bool(m.group(1)), j, k))
    return out


def awaits(text):
    """Every await in `text`: (line number, its expression, the function it
    is in, the calls enclosing it, whether a note covers it)."""
    code = strip_comments(text)
    lines = text.split("\n")
    fns = functions(code)
    out = []
    for m in re.finditer(r"\.await\b", code):
        pos = m.start()
        line = code.count("\n", 0, pos)
        fn = None
        for name, _, a, b in fns:
            if a < pos < b and (fn is None or a > fn[1]):
                fn = (name, a)
        near = lines[max(0, line - LOOKBACK) : line + 1]
        noted = any(NOTE.search(l) for l in near)
        out.append((line + 1, statement_before(code, pos).strip(), fn[0] if fn else None,
                    enclosing_calls(code, pos), noted))
    return out, fns, code


def classify(srcs):
    """For each await: (path, line, expression, how), how being one of
    "limit", "callee", "caller", "note", or None if unbounded."""
    found = []  # (path, line, expr, fn, calls, noted)
    all_fns = {}  # name -> list of (path, is_async)
    calls_at = {}  # callee name -> list of (path, bounded position?)
    for path, text in srcs:
        aw, fns, code = awaits(text)
        for name, is_async, _, _ in fns:
            all_fns.setdefault(name, []).append(is_async)
        for line, expr, fn, calls, noted in aw:
            found.append((path, line, expr, fn, calls, noted))
    async_fns = {n for n, v in all_fns.items() if any(v)}

    def limited(expr, calls):
        tail = expr.split("\n")[-1]
        return (bool(re.search(r"\btimeout\s*\(", expr)) or bool(SLEEPS.search(expr))
                or ".with_conn(" in expr or any(c in ("timeout", "with_conn") for c in calls))

    def callee(expr):
        names = [n for n in CALL.findall(expr) if n in async_fns]
        return names[-1] if names else None

    # A call site of an async fn is in a bounded position if the await of it
    # is limited (inside a timeout or a slot request).
    for path, line, expr, fn, calls, noted in found:
        c = callee(expr)
        if c:
            calls_at.setdefault(c, []).append(limited(expr, calls) or noted)

    bounded_fn = set()
    caller_bounded = {n for n, sites in calls_at.items() if sites and all(sites)}
    changed = True
    result = []
    while changed:
        changed = False
        result = []
        per_fn = {}
        for path, line, expr, fn, calls, noted in found:
            c = callee(expr)
            if limited(expr, calls):
                how = "limit"
            elif c and c in bounded_fn:
                how = "callee"
            elif fn in caller_bounded:
                how = "caller"
            elif noted:
                how = "note"
            else:
                how = None
            result.append((path, line, expr, how))
            if fn:
                per_fn.setdefault(fn, []).append(how is not None)
        for name, oks in per_fn.items():
            if all(oks) and name not in bounded_fn:
                bounded_fn.add(name)
                changed = True
        # an async fn with no awaits is bounded too
        for name in async_fns:
            if name not in per_fn and name not in bounded_fn:
                bounded_fn.add(name)
                changed = True
    return result


def sources(root):
    src = pathlib.Path(root) / "crates" / "lock-client" / "src"
    return [(p, non_test_text(p.read_text())) for p in sorted(src.glob("*.rs"))
            if p.name not in TEST_FILES]


def self_test():
    def run(code):
        return [(l, how) for _, l, _, how in classify([("x.rs", code)])]

    assert run("async fn f(c: &C) { c.query(1).await; }") == [(1, None)]
    assert run("async fn f(c: &C) { rt::timeout(d, c.query(1)).await; }") == [(1, "limit")]
    assert run("async fn f(c: &C) {\n tokio::time::timeout(\n d,\n c.query(1),\n )\n .await;\n}") \
        == [(6, "limit")]
    assert run("async fn f() { sleep(d).await; }") == [(1, "limit")]
    # inside a slot request's closure
    assert run("async fn f(s: &S) { s.with_conn(None, l, |c| Box::pin(async move { c.q().await })).await; }") \
        == [(1, "limit"), (1, "limit")]
    # callee bounded
    assert run("async fn g() { sleep(d).await; }\nasync fn f() { g().await; }") \
        == [(1, "limit"), (2, "callee")]
    # caller bounded: only awaited under a timeout
    assert run("async fn g(c: &C) { c.q().await; }\nasync fn f(c: &C) { timeout(d, g(c)).await; }") \
        == [(1, "caller"), (2, "limit")]
    # ... but not when one call site is not
    assert run("async fn g(c: &C) { c.q().await; }\nasync fn f(c: &C) { timeout(d, g(c)).await; g(c).await; }") \
        == [(1, None), (2, "limit"), (2, None)]
    # notes
    assert run("async fn f(m: &M) {\n // await-audit: task: x\n m.lock().await;\n}") == [(3, "note")]
    assert run("async fn f(m: &M) {\n // await-audit: task:\n m.lock().await;\n}") == [(3, None)]
    assert run("async fn f(m: &M) {\n // await-audit: task: x\n\n\n\n m.lock().await;\n}") == [(6, None)]
    # comments and strings are not code
    assert run("async fn f() { let s = \".await\"; } // x.await") == []
    # tests are not scanned
    code = "async fn f(c: &C) { c.q().await; }\n#[cfg(test)]\nmod tests {\n async fn t(c: &C) { c.q().await; }\n}\n"
    assert [(l, h) for _, l, _, h in classify([("x.rs", non_test_text(code))])] == [(1, None)]
    print("self-test ok")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--root", default=pathlib.Path(__file__).resolve().parent.parent)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("-v", "--verbose", action="store_true", help="print every await and its bound")
    a = ap.parse_args()
    if a.self_test:
        self_test()
        return 0
    res = classify(sources(a.root))
    counts = {}
    for path, line, expr, how in res:
        counts[how] = counts.get(how, 0) + 1
        if how is None or a.verbose:
            short = " ".join(expr.split())[-90:]
            label = how or "UNBOUNDED"
            print(f"{path.relative_to(a.root) if hasattr(path, 'relative_to') else path}:{line}: {label}: {short}.await")
    bad = counts.get(None, 0)
    print(f"{len(res)} awaits: {counts.get('limit', 0)} bounded by a limit, "
          f"{counts.get('callee', 0)} by their callee, {counts.get('caller', 0)} by their callers, "
          f"{counts.get('note', 0)} by a note; {bad} unbounded")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
