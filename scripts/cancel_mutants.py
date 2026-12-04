#!/usr/bin/env python3
"""Mutation check for the cancellation tests.

Each mutant breaks one cancellation rule in the client crate and names the
tests that must then fail. A mutant whose tests still pass means those tests
cannot see that mistake. The baseline must pass first.

    python3 scripts/cancel_mutants.py [--only NAME]

Each mutant edits a source file in place and restores it afterwards (also on
Ctrl-C). Do not edit the client crate while it runs. About 5 minutes.
"""

from __future__ import annotations

import argparse
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "crates/lock-client/src"

CANCEL = ["--test", "cancellation", "--test", "cancellation_prop"]
LIB = ["--lib"]

# name, file, old text, new text, test selection, what it breaks
MUTANTS = [
    ("claim-never-freed", "client.rs", ".remove(&self.key);", ".get(&self.key);",
     CANCEL, "a dropped acquire keeps its key in use"),
    ("lease-not-aborted", "client.rs", "self.task.abort();", "let _ = &self.task;",
     CANCEL, "a dropped Lease keeps renewing"),
    ("dead-lease-returned", "client.rs",
     "if !lock_core::is_valid(self.driver.core, s, self.driver.now()) =>",
     "if false =>",
     CANCEL, "a starved acquire returns a lease that is already dead"),
    ("stale-held-status", "client.rs",
     "if s == LeaseStatus::Held && self.task.is_finished() {", "if false {",
     CANCEL, "a Lease whose task stopped still says Held"),
    ("claim-drop-unwrap", "client.rs", ".unwrap_or_else(|poisoned| poisoned.into_inner())",
     ".unwrap()", LIB, "dropping a Claim panics on a poisoned set"),
    ("fenced-unbounded", "dsql.rs", ".with_conn(Some(self.fenced_wait), async",
     ".with_conn(None, async", LIB, "fenced waits for the connection with no timeout"),
    ("connection-kept-after-drop", "dsql.rs", "*self.conn = Slot::Empty;", "();",
     LIB, "a dropped request leaves its connection in the slot"),
]


def cargo(args: list[str]) -> tuple[int, str]:
    p = subprocess.run(
        ["cargo", "test", "-q", "-p", "distributed-lock-client", "--all-features", *args],
        cwd=ROOT, capture_output=True, text=True, timeout=900,
    )
    return p.returncode, p.stdout + p.stderr


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--only", help="run one mutant by name")
    ap.add_argument("--prop-only", action="store_true",
                    help="run only the random-sequence test against the mutants of client.rs")
    a = ap.parse_args()
    if a.prop_only:
        global CANCEL, MUTANTS
        CANCEL = ["--test", "cancellation_prop"]
        MUTANTS = [(n, f, o, w, CANCEL, d) for n, f, o, w, sel, d in MUTANTS
                   if sel is not LIB and n != "stale-held-status"]
    mutants = [m for m in MUTANTS if not a.only or m[0] == a.only]
    if not mutants:
        print(f"no mutant named {a.only}", file=sys.stderr)
        return 2

    for sel in (CANCEL, LIB):
        rc, out = cargo(sel)
        if rc != 0:
            print(f"baseline fails ({' '.join(sel)}):\n{out[-2000:]}", file=sys.stderr)
            return 2
    print("baseline passes")

    survived = []
    for name, fname, old, new, sel, what in mutants:
        path = SRC / fname
        original = path.read_text()
        if original.count(old) != 1:
            print(f"{name}: expected one occurrence of {old!r}, found {original.count(old)}",
                  file=sys.stderr)
            survived.append(name)
            continue
        started = time.time()
        try:
            path.write_text(original.replace(old, new))
            rc, out = cargo(sel)
        finally:
            path.write_text(original)
        if "error[" in out or "could not compile" in out:
            print(f"{name}: the mutant does not compile\n{out[-1500:]}", file=sys.stderr)
            survived.append(name)
            continue
        verdict = "caught" if rc != 0 else "SURVIVED"
        failed = sorted({l.split()[1] for l in out.splitlines()
                         if l.startswith("test ") and l.endswith("FAILED")})
        print(f"{name:28} {verdict:9} {time.time() - started:4.0f}s  {what}"
              + (f"\n{'':38}by {', '.join(failed)}" if failed else ""))
        if rc == 0:
            survived.append(name)
    if survived:
        print(f"\nnot caught: {', '.join(survived)}")
        return 1
    print("\nevery mutant is caught")
    return 0


if __name__ == "__main__":
    sys.exit(main())
