#!/usr/bin/env python3
"""Expectation gate for Veil model checks.

A Veil model-check result is information, not a Lean error: a build succeeds
whether a check finds a violation or not. This gate makes the results
checkable. Every `#model_check` or `#simulate` command in a model must be
directly preceded by a comment

    -- expect: no violation
    -- expect: violates <property>

and the gate requires the build log to report exactly one result per command
(matched by source line), with the expected verdict and, for a violation,
the expected property.

  veil_expect.py check MODEL.lean BUILD.log [--not-exhaustive]

Exit status 0 when every check matches, 1 otherwise. `--not-exhaustive` marks
a "no violation" result as not conclusive (depth-bounded or random-walk runs)
and lets an expected violation that was not found be reported as MISSED.
"""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path

COMMAND = re.compile(r"^\s*#(model_check|simulate)\b")
EXPECT = re.compile(r"^\s*--\s*expect:\s*(no violation|violates\s+(\w+))\s*$")
RESULT = re.compile(
    r"^info: (?P<file>\S+?\.lean):(?P<line>\d+):\d+: "
    r"(?:(?P<ok>✅ No violation[^\n]*)|❌ Violation: (?P<kind>\w+)(?: \(violates: (?P<props>[^)]*)\))?)"
)


@dataclass(frozen=True)
class Expectation:
    line: int  # 1-based line of the #model_check / #simulate command
    violation: str | None  # property name, or None for "no violation"


@dataclass(frozen=True)
class Result:
    line: int
    violation: bool
    kind: str  # "no_violation" or the violation kind, e.g. safety_failure
    props: tuple[str, ...]
    text: str


class SpecError(Exception):
    pass


def expectations(source: str) -> list[Expectation]:
    """The expectation of every check command, in source order."""
    lines = source.splitlines()
    out = []
    for i, line in enumerate(lines):
        if not COMMAND.match(line):
            continue
        j = i - 1
        m = EXPECT.match(lines[j]) if j >= 0 else None
        if not m:
            raise SpecError(f"line {i + 1}: `{line.strip()}` has no `-- expect:` comment directly above it")
        out.append(Expectation(i + 1, m.group(2)))
    if not out:
        raise SpecError("no #model_check or #simulate commands found")
    return out


def results(log: str, file_suffix: str) -> list[Result]:
    """Every check result the log reports for the file ending in `file_suffix`."""
    out = []
    for line in log.splitlines():
        m = RESULT.match(line)
        if not m or not m.group("file").endswith(file_suffix):
            continue
        if m.group("ok"):
            out.append(Result(int(m.group("line")), False, "no_violation", (), m.group("ok").strip()))
        else:
            props = tuple(p.strip() for p in (m.group("props") or "").split(",") if p.strip())
            text = line.split(": ", 2)[-1].strip()
            out.append(Result(int(m.group("line")), True, m.group("kind"), props, text))
    return out


@dataclass(frozen=True)
class Verdict:
    line: int
    expected: str
    found: str
    ok: bool
    note: str


def compare(exps: list[Expectation], res: list[Result], exhaustive: bool = True) -> list[Verdict]:
    """One verdict per expectation, plus one failing verdict per result that
    matches no check or duplicates another."""
    by_line: dict[int, list[Result]] = {}
    for r in res:
        by_line.setdefault(r.line, []).append(r)
    out = []
    lines = {e.line for e in exps}
    for e in exps:
        want = "no violation" if e.violation is None else f"violates {e.violation}"
        got = by_line.get(e.line, [])
        if not got:
            out.append(Verdict(e.line, want, "(no result)", False, "MISSING: the check produced no result"))
            continue
        if len(got) > 1:
            out.append(Verdict(e.line, want, f"{len(got)} results", False, "DUPLICATE results for one check"))
            continue
        r = got[0]
        if e.violation is None:
            if r.violation:
                out.append(Verdict(e.line, want, r.text, False, "UNEXPECTED VIOLATION"))
            elif exhaustive:
                out.append(Verdict(e.line, want, r.text, True, "as expected"))
            else:
                out.append(Verdict(e.line, want, r.text, True, "as expected (not exhaustive: only the explored part)"))
        else:
            if not r.violation:
                note = "MISSED: expected a violation"
                if not exhaustive:
                    note += " (not exhaustive: the search may not have reached it)"
                out.append(Verdict(e.line, want, r.text, False, note))
            elif r.kind != "safety_failure" or e.violation not in r.props:
                out.append(Verdict(e.line, want, r.text, False, "WRONG VIOLATION"))
            else:
                out.append(Verdict(e.line, want, r.text, True, "as expected"))
    for r in res:
        if r.line not in lines:
            out.append(Verdict(r.line, "(no check here)", r.text, False, "EXTRA result at a line with no check"))
    return out


def report(verdicts: list[Verdict], names: list[str] | None = None) -> bool:
    ok = all(v.ok for v in verdicts)
    for i, v in enumerate(verdicts):
        label = names[i] if names and i < len(names) else f"line {v.line}"
        print(f"  {label:16} expected {v.expected:42} {v.note}")
        if not v.ok:
            print(f"  {'':16} got      {v.found}")
    return ok


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.add_argument("model", type=Path)
    c.add_argument("log", type=Path)
    c.add_argument("--not-exhaustive", action="store_true")
    a = p.parse_args()
    try:
        exps = expectations(a.model.read_text())
    except SpecError as e:
        print(f"veil_expect: {a.model}: {e}")
        return 1
    if not a.log.exists():
        print(f"veil_expect: no build log at {a.log}")
        return 1
    res = results(a.log.read_text(), "/" + a.model.name)
    print(f"model-check expectations ({a.model.name}):")
    ok = report(compare(exps, res, exhaustive=not a.not_exhaustive))
    print("all checks match their expectations" if ok else "SOME CHECKS DO NOT MATCH THEIR EXPECTATIONS")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
