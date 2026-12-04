#!/usr/bin/env python3
"""Audit of waits on shared resources in the client crate (futurelock).

A future that waits on something another future holds, in a task that does
not poll the holder, never finishes (futurelock). The client avoids it in
two ways: every such wait is bounded by a timeout, or it waits only on a
task the runtime always polls. This script finds the waits that could be
the first kind and requires each to say which way it is safe.

It scans the non-test code of crates/lock-client/src for:

    .lock().await  .acquire().await  .acquire_owned().await
    .read().await  .write().await    .recv().await
    .send(x).await  .changed().await  .notified().await  .join().await
    rx.await  h.await  handle.await  task.await

(`.read().await` and `.write().await` with no arguments are lock guards;
the store's `read(key)` takes an argument and is not matched.)

Each match needs a comment on the same line or in the three lines above:

    // await-audit: bounded: <why a timeout limits it>
    // await-audit: task: <the spawned task it waits on, and why that
    //                     task is always polled>
    // await-audit: local: <why nothing else can hold the resource>

`bounded` means a timeout covers the wait on every path that reaches it
(say which). `task` means the holder is a spawned task, not a caller's
future. `local` means the resource is created and dropped inside the one
future that waits on it.

Run from anywhere: scripts/audit-awaits.py [--root DIR]. Exit status 1 if
any wait is unannotated. scripts/audit-awaits.py --self-test checks the
scanner itself.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys

WAITS = re.compile(
    r"""
    \.lock\(\)\.await
  | \.acquire(?:_owned)?\(\)\.await
  | \.(?:read|write)\(\)\.await
  | \.recv\(\)\.await
  | \.send\([^)\s][^;]*\)\s*\.await
  | \.changed\(\)\.await
  | \.notified\(\)(?:\.await)?
  | \.join\(\)\.await
  | \b(?:rx|h|handle|task)\.await
    """,
    re.VERBOSE,
)
NOTE = re.compile(r"//\s*await-audit:\s*(bounded|task|local)\s*:\s*\S")
LOOKBACK = 3


def non_test_lines(text):
    """The lines before the first `#[cfg(test)]` that opens a `mod`."""
    lines = text.split("\n")
    for i, line in enumerate(lines):
        if line.strip() == "#[cfg(test)]":
            nxt = next((l.strip() for l in lines[i + 1 :] if l.strip()), "")
            if nxt.startswith("mod ") or nxt.startswith("pub mod "):
                return lines[:i]
    return lines


def scan(text):
    """(line number, source) of every wait without a note."""
    lines = non_test_lines(text)
    out = []
    for i, line in enumerate(lines):
        code = line.split("//", 1)[0]
        if not WAITS.search(code):
            continue
        near = lines[max(0, i - LOOKBACK) : i + 1]
        if not any(NOTE.search(l) for l in near):
            out.append((i + 1, line.strip()))
    return out


def audit(root):
    src = pathlib.Path(root) / "crates" / "lock-client" / "src"
    bad = []
    total = 0
    for path in sorted(src.glob("*.rs")):
        text = path.read_text()
        lines = non_test_lines(text)
        total += sum(1 for l in lines if WAITS.search(l.split("//", 1)[0]))
        for n, line in scan(text):
            bad.append((path, n, line))
    return total, bad


def self_test():
    ok = "// await-audit: bounded: timeout below\nlet g = m.lock().await;\n"
    assert scan(ok) == []
    assert scan("let g = m.lock().await;\n") == [(1, "let g = m.lock().await;")]
    assert scan("let r = rx.await;\n")
    assert scan("store.read(key).await;\n") == []  # takes an argument
    assert scan("let g = l.read().await;\n")
    assert scan("tx.send(x).await.ok();\n")
    assert scan("// m.lock().await in a comment\n") == []
    assert scan("// await-audit: task: x\n\n\n\n\nm.lock().await;\n")  # too far
    assert scan("// await-audit: task:\nm.lock().await;\n")  # no reason
    code = "m.lock().await;\n#[cfg(test)]\nmod tests {\n m.lock().await;\n}\n"
    assert scan(code) == [(1, "m.lock().await;")]  # tests are not scanned
    print("self-test ok")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--root", default=pathlib.Path(__file__).resolve().parent.parent)
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args()
    if a.self_test:
        self_test()
        return 0
    total, bad = audit(a.root)
    for path, n, line in bad:
        print(f"{path}:{n}: wait without an `await-audit:` note: {line}")
    print(f"{total} waits checked, {len(bad)} unannotated")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
