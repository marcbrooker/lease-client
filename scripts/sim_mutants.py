#!/usr/bin/env python3
"""Mutation checks for the simulation's oracles.

Each mutant is a one-line change to the library that a particular oracle
must catch. For each, this script applies the change, runs the simulation
test that should fail, and checks it fails with the expected message. A
mutant the simulation does not catch means an oracle, or the fault it
depends on, has stopped working.

The mutants are applied in a separate git worktree, never in your checkout:
target/mutants/worktree, a detached checkout of HEAD plus your uncommitted
changes to tracked files, your untracked files under crates/, and your
Cargo.lock. It builds into its own target/mutants/target, so it does not wait
on, or invalidate, the build in your checkout. If the script is killed
midway, your files are untouched; the next run replaces the worktree. Only
one run at a time may use target/mutants.

The last two mutants are caught only by the Veil model monitor
(tests/monitor.rs) and need its oracle: run scripts/build-veil-oracle.sh
first.

  python3 scripts/sim_mutants.py              # all mutants, about 10 minutes
  python3 scripts/sim_mutants.py --committed  # HEAD only, ignoring local changes
  python3 scripts/sim_mutants.py --list
  python3 scripts/sim_mutants.py hold+20      # one mutant

The first run builds the dependencies into target/mutants/target, which
takes a few minutes more.

Exit status 0 only if every selected mutant is caught.
"""

import argparse
import fcntl
import os
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MUTANTS_DIR = ROOT / "target" / "mutants"


@dataclass
class Mutant:
    name: str
    why: str
    file: str
    old: str
    new: str
    test: str  # test name filter in crates/lock-sim/tests/<suite>.rs
    expect: str  # text the failure must contain
    seeds: int = 200
    # "sim", or "monitor" for the Veil model monitor (tests/monitor.rs),
    # which needs the oracle from scripts/build-veil-oracle.sh.
    suite: str = "sim"


MUTANTS = [
    Mutant(
        "hold+20",
        "a hold window 20 ms too large: two leases overlap",
        "crates/lock-client/src/client.rs",
        "        )\n        .ok_or_else(|| {",
        "        )\n        .map(|mut c| {\n            c.hold += 20;\n            c\n        })\n        .ok_or_else(|| {",
        "nominal",
        "P1 (validity intervals overlap)",
    ),
    Mutant(
        "resolve-from-response",
        "the resolving read after an Unknown write dates the lease from the response (P7)",
        "crates/lock-core/src/lib.rs",
        """                Some(record) => match own_write(me, record, cur, pending) {
                    Some(at) => hold(record, at),
                    None => {
                        // Not (yet) ours.""",
        """                Some(record) => match own_write(me, record, cur, pending) {
                    Some(_) => hold(record, now),
                    None => {
                        // Not (yet) ours.""",
        "nominal",
        "P1 (validity intervals overlap)",
    ),
    Mutant(
        "no-own-write",
        "own_write never recognises the client's own write",
        "crates/lock-core/src/lib.rs",
        """    if written_by(me, r, cur) {
        return Some(cur.at);
    }""",
        """    if written_by(me, r, cur) && false {
        return Some(cur.at);
    }""",
        "nominal",
        "not exercised",
    ),
    Mutant(
        "no-poll",
        "waiters do not poll, so a takeover after a crash can take two leases (P9)",
        # Since the heartbeat schedule and retry cap also use `poll`
        # (lock_core::next_heartbeat, retry_delay), mutate only the waiter's
        # wake-up, as the proof mutant wake-at-lease-end does.
        "crates/lock-core/src/lib.rs",
        """    if now <= lease_end && lease_end - now > cfg.poll {
        now + cfg.poll
    } else {
        lease_end
    }""",
        """    lease_end""",
        "crashes",
        "P9",
    ),
    # The liveness checks (`Liveness` in crates/lock-sim/src/lib.rs) must
    # catch the timing bugs of issues #14 and #20 come back.
    Mutant(
        "retry-delay-uncapped",
        "a retry waits longer than the heartbeat period (issue #14)",
        "crates/lock-core/src/lib.rs",
        "    if !has_token || doubled > cfg.poll {",
        "    if !has_token {",
        "nominal",
        "liveness",
    ),
    Mutant(
        "retry-no-last-read",
        "a retry is put off past the last moment it could be answered (issue #20)",
        "crates/lock-core/src/lib.rs",
        "                } else if now < last {",
        "                } else if false {",
        "nominal",
        "liveness",
    ),
    Mutant(
        "no-late-writes",
        "the store applies every write on time: the late-landing fault is gone",
        "crates/lock-sim/src/lib.rs",
        "pub const LATE_WRITE_RATE: f64 = 0.03;",
        "pub const LATE_WRITE_RATE: f64 = 0.0;",
        "nominal",
        "not exercised",
    ),
    # The two below must be caught by the Veil model monitor. Neither breaks
    # P1-P3 in the simulation. tests/sim.rs misses the first in 200 seeds,
    # and notices the second only because the ReadFailed transitions it must
    # cover stop happening; the monitor sees a broken `E` at once.
    Mutant(
        "pending-from-latest",
        "a landed pending write dates the lease from the newest request (P7; "
        "too small a window for the P1 oracles)",
        "crates/lock-core/src/lib.rs",
        """        return Some(cur.at);
    }
    match pending {
        Some(p) => {
            if written_by(me, r, p) {
                Some(p.at)""",
        """        return Some(cur.at);
    }
    match pending {
        Some(p) => {
            if written_by(me, r, p) {
                Some(cur.at)""",
        "nominal",
        "diverged from the model",
        seeds=120,
        suite="monitor",
    ),
    Mutant(
        "read-timeout-as-absent",
        "the driver reports a failed read as an absent record (breaks E, not P1-P3)",
        "crates/lock-client/src/client.rs",
        """                    self.backoff(deadline).await;
                    Ok(Some(Event::ReadFailed))""",
        """                    self.backoff(deadline).await;
                    Ok(Some(Event::ReadDone(None)))""",
        "nominal",
        "diverged from the model",
        seeds=4,
        suite="monitor",
    ),
]

ORACLE = ROOT / "target" / "veil-oracle" / "ModelCheckerMain"

def git(*args: str, cwd: Path, **kw) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, **kw)


def prepare_worktree(committed: bool) -> Path:
    """Creates target/mutants/worktree and returns the lock_client directory
    in it."""
    top = Path(git("rev-parse", "--show-toplevel", cwd=ROOT, text=True).stdout.strip())
    rel = ROOT.relative_to(top)
    wt = MUTANTS_DIR / "worktree"
    remove_worktree(top, wt)
    git("worktree", "add", "--detach", str(wt), "HEAD", cwd=top)
    dest = wt / rel
    if not committed:
        diff = git("diff", "HEAD", "--binary", "--", str(rel), cwd=top).stdout
        if diff:
            git("apply", "--whitespace=nowarn", cwd=wt, input=diff)
        untracked = git("ls-files", "--others", "--exclude-standard", "-z", "--",
                        str(rel / "crates"), cwd=top, text=True).stdout
        for f in filter(None, untracked.split("\0")):
            (wt / f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(top / f, wt / f)
    # Cargo.lock may have local changes; copy it so the worktree resolves
    # the same dependencies as the checkout.
    if (ROOT / "Cargo.lock").exists():
        shutil.copy2(ROOT / "Cargo.lock", dest / "Cargo.lock")
    return dest


def remove_worktree(top: Path, wt: Path) -> None:
    if wt.exists():
        subprocess.run(["git", "worktree", "remove", "--force", str(wt)], cwd=top,
                       capture_output=True)
        shutil.rmtree(wt, ignore_errors=True)
    subprocess.run(["git", "worktree", "prune"], cwd=top, capture_output=True)


def run(m: Mutant, tree: Path) -> bool:
    path = tree / m.file
    original = path.read_text()
    if original.count(m.old) != 1:
        print(f"  {m.name}: the code to mutate was not found exactly once in {m.file}")
        return False
    try:
        path.write_text(original.replace(m.old, m.new, 1))
        env = dict(os.environ, LOCK_SIM_SEEDS=str(m.seeds),
                   CARGO_TARGET_DIR=str(MUTANTS_DIR / "target"),
                   LOCK_SIM_VEIL_ORACLE=str(ORACLE))
        env.pop("LOCK_SIM_SEED", None)
        cmd = ["cargo", "test", "-q", "-p", "lock-sim", "--release", "--test", m.suite, m.test]
        if m.suite == "monitor":
            cmd += ["--", "--ignored"]
        p = subprocess.run(cmd, cwd=tree, env=env, capture_output=True, text=True)
    finally:
        # Each mutant runs alone; the worktree is not the checkout, so this
        # matters only for the mutants that follow.
        path.write_text(original)
    out = p.stdout + p.stderr
    if p.returncode == 0:
        print(f"  {m.name}: NOT CAUGHT ({m.why})")
        return False
    if m.expect not in out:
        line = next((l for l in out.splitlines() if "panicked" in l or "error" in l), "?")
        print(f"  {m.name}: failed, but not with {m.expect!r}: {line.strip()}")
        return False
    detail = next((l.strip() for l in out.splitlines() if m.expect in l), "")
    print(f"  {m.name}: caught ({detail[:110]})")
    return True


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*", help="mutants to run (default: all)")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--committed", action="store_true",
                    help="test HEAD as committed, without local changes")
    a = ap.parse_args()
    if a.list:
        for m in MUTANTS:
            print(f"{m.name:24} {m.why}")
        return 0
    chosen = [m for m in MUTANTS if not a.names or m.name in a.names]
    unknown = set(a.names) - {m.name for m in MUTANTS}
    if unknown:
        print(f"unknown mutants: {sorted(unknown)}", file=sys.stderr)
        return 2
    if any(m.suite == "monitor" for m in chosen) and not ORACLE.exists():
        print(f"no Veil oracle at {ORACLE}: run scripts/build-veil-oracle.sh", file=sys.stderr)
        return 2
    MUTANTS_DIR.mkdir(parents=True, exist_ok=True)
    with open(MUTANTS_DIR / ".lock", "w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print(f"another sim_mutants.py run is using {MUTANTS_DIR}", file=sys.stderr)
            return 2
        top = Path(git("rev-parse", "--show-toplevel", cwd=ROOT, text=True).stdout.strip())
        try:
            tree = prepare_worktree(a.committed)
            what = "HEAD" if a.committed else "HEAD plus local changes"
            print(f"{len(chosen)} mutant(s), in a worktree of {what}; "
                  "each must make the simulation fail:")
            ok = [run(m, tree) for m in chosen]
        finally:
            remove_worktree(top, MUTANTS_DIR / "worktree")
    print("all caught" if all(ok) else f"{ok.count(False)} not caught")
    return 0 if all(ok) else 1


if __name__ == "__main__":
    sys.exit(main())
