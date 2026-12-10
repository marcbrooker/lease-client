#!/usr/bin/env python3
"""Mutation check for the cancellation tests.

Each mutant breaks one cancellation rule in the client crate and names the
tests that must then fail. A mutant whose tests still pass means those tests
cannot see that mistake. The baseline must pass first.

    python3 scripts/cancel_mutants.py [--only NAME]

Each mutant edits a source file in place and restores it afterwards (also on
Ctrl-C). Do not edit the client crate while it runs. About 10 minutes. The
Shuttle mutants run tests/shuttle.rs in the Shuttle build
(`SHUTTLE_ITERATIONS`, default 1000 here).
"""

from __future__ import annotations

import argparse
import os
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "crates/lock-client/src"

CANCEL = ["--test", "cancellation", "--test", "cancellation_prop"]
LIB = ["--lib"]
# tests/shuttle.rs, in the Shuttle build (see run_shuttle).
SHUTTLE = ["--release", "--test", "shuttle"]
# The DynamoDB answer-sequence tests (fake endpoint, no AWS account).
DYNAMO = ["--test", "dynamodb_faults", "--", "every_"]
# A runtime shut down while a Lease is held (issue #39).
SHUTDOWN = ["--test", "runtime_shutdown_guard", "--test", "stopped_task_guard"]

# name, file, old text, new text, test selection, what it breaks
MUTANTS = [
    ("claim-never-freed", "client.rs", ".remove(&self.key);", ".get(&self.key);",
     CANCEL, "a dropped acquire keeps its key in use"),
    ("lease-not-aborted", "client.rs", "self.task.abort();", "let _ = &self.task;",
     CANCEL, "a dropped Lease keeps renewing"),
    ("dead-lease-returned", "client.rs",
     "&& !lock_core::is_valid(self.driver.core, s, self.driver.now())",
     "&& false",
     CANCEL, "a starved acquire returns a lease that is already dead"),
    ("stale-held-status", "client.rs",
     "if s == LeaseStatus::Held && finished {", "if false {",
     CANCEL, "a Lease whose task stopped still says Held"),
    ("claim-drop-unwrap", "client.rs", ".unwrap_or_else(|poisoned| poisoned.into_inner())",
     ".unwrap()", LIB, "dropping a Claim panics on a poisoned set"),
    ("fenced-unbounded", "dsql.rs", "                Some(self.fenced_wait),\n",
     "                None,\n", LIB, "fenced waits for the connection with no timeout"),
    ("connection-kept-after-drop", "conn_slot.rs", "*self.conn = Slot::Empty;", "();",
     LIB, "a dropped request leaves its connection in the slot"),
    # Races only the Shuttle tests can see.
    # Both stops: the abort, and the flag the holder checks before a heartbeat.
    ("lease-not-aborted-shuttle", "client.rs",
     "self.shared.dropped.store(true, Ordering::SeqCst);\n        self.task.abort();",
     "let _ = &self.task;",
     SHUTTLE, "a dropped Lease keeps renewing (Shuttle)"),
    ("claim-never-freed-shuttle", "client.rs", ".remove(&self.key);", ".get(&self.key);",
     SHUTTLE, "a key stays in use after concurrent acquires end (Shuttle)"),
    ("idle-state-not-published", "client.rs",
     "            shared.set(s);\n            let perform",
     "            if !matches!(s, State::Idle) {\n                shared.set(s);\n            }\n            let perform",
     SHUTTLE, "a session that ended keeps its guard"),
    ("failed-before-idle", "client.rs",
     "        shared.set(State::Idle);\n        let _ = status.send(LeaseStatus::Failed(e.to_string()));",
     "        let _ = status.send(LeaseStatus::Failed(e.to_string()));\n        shared.set(State::Idle);",
     SHUTTLE, "status says Failed while the guard is still out"),
    ("connection-kept-after-drop-shuttle", "conn_slot.rs", "*self.conn = Slot::Empty;", "();",
     SHUTTLE, "a connection is reused after its request was dropped (Shuttle)"),
    ("connect-not-shared", "conn_slot.rs", "Slot::Connecting(h) => Some(h.await),",
     "Slot::Connecting(_) => Some(match std::mem::replace(&mut *guard, Slot::Empty) "
     "{ Slot::Connecting(h) => h.await, _ => unreachable!() }),",
     SHUTTLE, "a cancelled request's connect is lost, and the next starts another"),
    # DynamoDB answers the adapter must not misread, caught by the
    # answer-sequence tests only if each sequence gets every attempt it
    # lists, including on a client with one attempt (issue #37).
    ("cas-500-fatal", "dynamodb.rs",
     '                    _ => (WriteAnswer::Unknown, None, retried(format!("{e}"))),',
     '                    _ if certain => (WriteAnswer::Fatal, None, format!("{e}")),\n'
     '                    _ => (WriteAnswer::Unknown, None, retried(format!("{e}"))),',
     DYNAMO, "cas calls a 500 on its only attempt Fatal"),
    ("cas-drop-fatal", "dynamodb.rs",
     '            Err(e) => (WriteAnswer::Unknown, None, format!("{e}")),',
     '            Err(e) => (WriteAnswer::Fatal, None, format!("{e}")),',
     DYNAMO, "cas calls a dropped connection Fatal"),
    ("fenced-500-retry", "dynamodb.rs",
     '                    _ => FencedOutcome::Unknown(format!("{e}")),',
     '                    _ => FencedOutcome::Retry(format!("{e}")),',
     DYNAMO, "fenced calls a 500 on its only attempt Retry"),
    ("fenced-drop-retry", "dynamodb.rs",
     '            Err(e) => FencedOutcome::Unknown(format!("{e}")),',
     '            Err(e) => FencedOutcome::Retry(format!("{e}")),',
     DYNAMO, "fenced calls a dropped connection Retry"),
    ("conflict-resent-after-applied", "dynamodb.rs",
     "if conflict && attempts.not_applied_holds() && conflicts < CONFLICT_RETRIES {",
     "if conflict && conflicts < CONFLICT_RETRIES {",
     DYNAMO, "cas sends again after a conflict when an earlier attempt may have applied"),
    # DSQL fenced outcomes, each case's one label, caught by the contract
    # test's exact table and the issue's reproducer (issue #38).
    ("fenced-unknown-before-commit", "dsql.rs",
     "        Failure::NotApplied(m) | Failure::Unknown(m) => FencedOutcome::Retry(m),",
     "        Failure::NotApplied(m) => FencedOutcome::Retry(m),\n"
     "        Failure::Unknown(m) => FencedOutcome::Unknown(m),",
     LIB, "a dropped connection before COMMIT is Unknown"),
    ("fenced-rollback-answer-kept", "dsql.rs",
     "                            if tx.rollback().await.is_err() {\n"
     "                                c.close();\n"
     "                            }",
     "                            tx.rollback().await?;",
     LIB, "a lost lock whose ROLLBACK failed is not Rejected"),
    ("failed-rollback-connection-kept", "dsql.rs",
     "                                c.close();\n", "",
     LIB, "a connection whose ROLLBACK failed is used again"),
    ("parameter-count-unchecked", "dsql.rs",
     "                            if want != st.params.len() {",
     "                            if false {",
     LIB, "a statement with too few parameters is not Fatal"),
    ("parameter-type-unchecked", "dsql.rs",
     "                                if wrong_type(&e) {",
     "                                if false {",
     LIB, "a parameter of the wrong type is not Fatal"),
    # The session's end belongs to the renewal task's future from its
    # creation, not to its body, which an unpolled task never runs (#39).
    # The code before the fix: the guard made in the body (three edits).
    ("session-over-in-body", "client.rs",
     ["            SessionOver(shared.clone()),\n",
      "    over: SessionOver,\n",
      "    let shared = over.0.clone();\n    let _over = over;\n"],
     ["            shared.clone(),\n",
      "    over: Arc<Shared>,\n",
      "    let shared = over;\n    let _over = SessionOver(shared.clone());\n"],
     SHUTDOWN, "a runtime shut down before the renewal task ran leaves the guard out"),
]


def cargo(args: list[str]) -> tuple[int, str]:
    if args is SHUTTLE:
        return run_shuttle()
    p = subprocess.run(
        ["cargo", "test", "-q", "-p", "distributed-lock-client", "--all-features", *args],
        cwd=ROOT, capture_output=True, text=True, timeout=900,
    )
    return p.returncode, p.stdout + p.stderr


def run_shuttle() -> tuple[int, str]:
    """tests/shuttle.rs in the Shuttle build, as scripts/shuttle.sh runs it."""
    env = dict(os.environ,
               RUSTFLAGS="--cfg distributed_lock_test_hooks --cfg shuttle",
               SHUTTLE_ITERATIONS=os.environ.get("SHUTTLE_ITERATIONS", "1000"))
    p = subprocess.run(
        ["cargo", "test", "-q", "-p", "distributed-lock-client", "--target-dir",
         str(ROOT / "target/shuttle"), *SHUTTLE],
        cwd=ROOT, env=env, capture_output=True, text=True, timeout=1800,
    )
    return p.returncode, p.stdout + p.stderr


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--only", help="run only these mutants (names, comma-separated)")
    ap.add_argument("--prop-only", action="store_true",
                    help="run only the random-sequence test against the mutants of client.rs")
    a = ap.parse_args()
    if a.prop_only:
        global CANCEL, MUTANTS
        CANCEL = ["--test", "cancellation_prop"]
        MUTANTS = [(n, f, o, w, CANCEL, d) for n, f, o, w, sel, d in MUTANTS
                   if sel not in (LIB, SHUTTLE, DYNAMO, SHUTDOWN) and n != "stale-held-status"]
    only = set(a.only.split(",")) if a.only else None
    mutants = [m for m in MUTANTS if not only or m[0] in only]
    if not mutants:
        print(f"no mutant named {a.only}", file=sys.stderr)
        return 2

    for sel in (CANCEL, LIB, SHUTTLE, DYNAMO, SHUTDOWN):
        rc, out = cargo(sel)
        if rc != 0:
            print(f"baseline fails ({' '.join(sel)}):\n{out[-2000:]}", file=sys.stderr)
            return 2
    print("baseline passes")

    survived = []
    for name, fname, old, new, sel, what in mutants:
        path = SRC / fname
        original = path.read_text()
        # One edit, or a list of edits (old, new) made together.
        edits = list(zip(old, new)) if isinstance(old, list) else [(old, new)]
        missing = [o for o, _ in edits if original.count(o) != 1]
        if missing:
            print(f"{name}: expected one occurrence of {missing[0]!r}, found "
                  f"{original.count(missing[0])}", file=sys.stderr)
            survived.append(name)
            continue
        mutated = original
        for o, n in edits:
            mutated = mutated.replace(o, n)
        started = time.time()
        try:
            path.write_text(mutated)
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
