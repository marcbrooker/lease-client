#!/usr/bin/env python3
"""Mutation checks for the proofs.

Each mutant is a small change to the Rust core or the Veil model that a
named proof or model check must reject. For each, this script applies the
change, rebuilds what it affects, and checks that it fails where expected:

- aeneas: re-extract the core with Charon and Aeneas, build
  verification/aeneas, and require an error inside one of the named
  theorems;
- refinement: the same, then build the refinement proofs
  (verification/refinement) and require an error inside one of the named
  theorems;
- veil: model-check the mutated Veil model on the standard instance (run 1
  only) and require a violation of the named property.

A mutant that builds cleanly means the proof no longer constrains that
behaviour.

The mutants are applied in a separate git worktree, never in your
checkout: target/proof-mutants/worktree, a detached checkout of HEAD plus
your uncommitted changes to tracked files. Its Lean workspaces are
copy-on-write clones of the checkout's built ones, so build
verification/aeneas (scripts/verify-aeneas.sh) and the joint workspace
(scripts/check-refinement.sh) in the checkout first, and install the
extraction tools (scripts/install-aeneas-tools.sh). If the script is killed
midway, your files are untouched; the next run replaces the worktree.

  python3 scripts/proof_mutants.py              # all mutants, about 30 minutes
  python3 scripts/proof_mutants.py --committed  # HEAD only, ignoring local changes
  python3 scripts/proof_mutants.py --list
  python3 scripts/proof_mutants.py config-poll  # one mutant

Exit status 0 only if every selected mutant is caught where expected.
"""

from __future__ import annotations

import argparse
import fcntl
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = ROOT / "target" / "proof-mutants"
TOOLS = Path(os.environ.get("LOCK_CLIENT_TOOLS",
                            ROOT / "target/verification-tools/aeneas-5a392f4"))
CORE = "crates/lock-core/src/lib.rs"
MODEL = "verification/veil/LockClient/Protocol.lean"


@dataclass
class Mutant:
    name: str
    why: str
    kind: str  # "aeneas", "refinement" or "veil"
    file: str
    old: str
    new: str
    # aeneas and refinement: theorems one of which must fail; veil: the
    # property the model check must report violated.
    expect: list[str]


# Per-field completeness (issue #4): every field of every write the core
# sends, and the fence of every `Acquired`, must be pinned by some proof. For
# each write site, each field of `Command::Cas` (its `expect` and every field
# of the `Record`) gets a mutant that changes only that field. `x ^ 1`
# changes a number without overflow. `check_field_matrix` fails if `Record`
# gains a field the matrix does not cover. Each entry: (site, field, old,
# new, theorems one of which must fail).
ACQUIRE_RECORD = """                let new = Record {
                    owner: me,
                    fence: v,
                    version: v,
                    released: false,
                    writer: nonce,
                };"""
HEARTBEAT = """                            expect: Some(version),
                            new: session_write(me, fence, version + 1, false, nonce),"""
RELEASE = """                expect: Some(version),
                new: session_write(me, fence, version + 1, true, nonce),"""


def _acquire(field: str, line: str, new: str) -> tuple[str, str]:
    assert line in ACQUIRE_RECORD, line
    return ACQUIRE_RECORD, ACQUIRE_RECORD.replace(line, new, 1)


def _session(block: str, args: str, new_args: str) -> tuple[str, str]:
    assert args in block, args
    return block, block.replace(args, new_args, 1)


FIELD_MATRIX = [
    # acquire: the write that takes the lock
    ("acquire", "expect", "                        expect: obs.version,",
     "                        expect: None,", ["decide_spec"]),
    ("acquire", "owner", *_acquire("owner", "owner: me,", "owner: me ^ 1,"), ["decide_spec"]),
    ("acquire", "fence", *_acquire("fence", "fence: v,", "fence: v ^ 1,"), ["decide_spec"]),
    ("acquire", "version", *_acquire("version", "version: v,", "version: v ^ 1,"), ["decide_spec"]),
    ("acquire", "released", *_acquire("released", "released: false,", "released: true,"),
     ["decide_sim"]),
    ("acquire", "writer", *_acquire("writer", "writer: nonce,", "writer: nonce ^ 1,"),
     ["decide_spec"]),
]
for _site, _block, _rel, _thm, _rel_thm in (
    ("heartbeat", HEARTBEAT, "false", "step_holding", ["step_release_asked", "step_holding_sim"]),
    ("release", RELEASE, "true", "release_held_spec", ["release_held_spec"]),
):
    _args = f"(me, fence, version + 1, {_rel}, nonce)"
    FIELD_MATRIX += [
        (_site, "expect", *_session(_block, "expect: Some(version),", "expect: None,"), [_thm]),
        (_site, "owner", *_session(_block, _args, f"(me ^ 1, fence, version + 1, {_rel}, nonce)"),
         [_thm]),
        (_site, "fence", *_session(_block, _args, f"(me, fence ^ 1, version + 1, {_rel}, nonce)"),
         [_thm]),
        (_site, "version", *_session(_block, _args, f"(me, fence, version, {_rel}, nonce)"), [_thm]),
        (_site, "released",
         *_session(_block, _args, f"(me, fence, version + 1, {'false' if _rel == 'true' else 'true'}, nonce)"),
         _rel_thm),
        (_site, "writer", *_session(_block, _args, f"(me, fence, version + 1, {_rel}, nonce ^ 1)"),
         [_thm]),
    ]
FIELD_MATRIX += [
    ("acquired-from-record", "fence", "        Command::Acquired { fence: r.fence },",
     "        Command::Acquired { fence: r.fence ^ 1 },", ["step_writing"]),
    ("acquired-on-write", "fence", "                Command::Acquired { fence },",
     "                Command::Acquired { fence: fence ^ 1 },", ["step_writing"]),
]

FIELD_MUTANTS = [
    Mutant(f"field-{site}-{field}", f"{site}: change only the {field} of what the core sends",
           "refinement", CORE, old, new, expect)
    for site, field, old, new, expect in FIELD_MATRIX
]


def check_field_matrix() -> None:
    """Every `Record` field, and `expect`, has a mutant at every write site."""
    src = (ROOT / CORE).read_text()
    m = re.search(r"pub struct Record \{(.*?)\n\}", src, re.S)
    fields = set(re.findall(r"pub (\w+):", m.group(1))) | {"expect"}
    for site in ("acquire", "heartbeat", "release"):
        have = {f for s, f, *_ in FIELD_MATRIX if s == site}
        if fields - have:
            sys.exit(f"field mutants: {site} has none for {', '.join(sorted(fields - have))}")


MUTANTS = [
    Mutant(
        "acquired-at-response",
        "an acquired lease is dated from the response, not the send (P7)",
        "aeneas", CORE,
        "                    lease_start: cur.at,\n",
        "                    lease_start: now,\n",
        ["step_writing"],
    ),
    Mutant(
        "renewed-at-response",
        "a renewed lease is dated from the response, not the send (P7)",
        "aeneas", CORE,
        "Event::CasOk => held(me, fence, bump(version), cur.at, pending, release, nonce),",
        "Event::CasOk => held(me, fence, bump(version), now, pending, release, nonce),",
        ["step_renewing"],
    ),
    Mutant(
        "forget-timed-out-write",
        "a write whose outcome was Unknown is forgotten, not kept as pending (P6)",
        "refinement", CORE,
        """                        // the pending write so a later conflict recognises it.
                        let obs = observe(r, None, now);
                        decide(cfg, me, deadline, obs, Some(cur), now, nonce)""",
        """                        // the pending write so a later conflict recognises it.
                        let obs = observe(r, None, now);
                        decide(cfg, me, deadline, obs, pending, now, nonce)""",
        ["step_resolving_sim"],
    ),
    Mutant(
        "read-forever",
        "an unresolved heartbeat is read for ever, past the lease",
        "aeneas", CORE,
        """            Event::ReadFailed => {
                if !is_valid(cfg, s, now) {
                    // As for `CasUnknown` above""",
        """            Event::ReadFailed => {
                if false {
                    // As for `CasUnknown` above""",
        ["step_release_spec"],
    ),
    Mutant(
        "ignore-release",
        "a Release during an outstanding heartbeat is dropped",
        "aeneas", CORE,
        """            // Remember the release; the heartbeat is still outstanding.
            Event::Release => (
                State::Renewing {
                    fence,
                    version,
                    lease_start,
                    cur,
                    pending,
                    release: true,""",
        """            // Remember the release; the heartbeat is still outstanding.
            Event::Release => (
                State::Renewing {
                    fence,
                    version,
                    lease_start,
                    cur,
                    pending,
                    release,""",
        ["step_release_spec"],
    ),
    Mutant(
        "wake-at-lease-end",
        "a waiter sleeps to the lease's end instead of polling (P9)",
        "aeneas", CORE,
        """    if now <= lease_end && lease_end - now > cfg.poll {
        now + cfg.poll
    } else {
        lease_end
    }""",
        """    let _ = now;
    lease_end""",
        ["wake_at_spec"],
    ),
    Mutant(
        "write-after-lease",
        "a waiter writes only once the lease is strictly exceeded, a millisecond late (P9)",
        "aeneas", CORE,
        "    obs.released || (now >= obs.at && now - obs.at >= cfg.lease)",
        "    obs.released || (now >= obs.at && now - obs.at > cfg.lease)",
        ["may_write_spec", "wake_frozen", "takeover_step"],
    ),
    Mutant(
        "config-poll",
        "the core is configured to poll once per lease (P9, the no-poll simulation mutant)",
        "aeneas", CORE,
        "            poll: if heartbeat == 0 { 1 } else { heartbeat },",
        "            poll: if heartbeat == 0 { 1 } else { lease },",
        ["config_spec"],
    ),
    Mutant(
        "heartbeat-fits-no-rate",
        "the heartbeat rule ignores the clock rate error",
        "aeneas", CORE,
        "    let raw = (timers * m + (m - r) - 1) / (m - r);",
        "    let raw = (timers * m + m - 1) / m;",
        ["heartbeat_fits_spec"],
    ),
    Mutant(
        "condition-never-holds",
        "a write that did not apply is always reported as Conflict",
        "aeneas", CORE,
        "        (Some(v), Some(r)) => r.version == v,",
        "        (Some(v), Some(r)) => r.version != r.version && v == v,",
        ["condition_holds_spec"],
    ),
    Mutant(
        "settle-ignores-retries",
        "a retried call that last saw 'not applied' reports 'not applied' (issue #2)",
        "aeneas", CORE,
        "            if attempts == 1 {",
        "            if attempts >= 1 {",
        ["settle_spec"],
    ),
    Mutant(
        "cas-fatal-if-uncertain",
        "a cas whose write may have landed reports Fatal when the read-back fails",
        "aeneas", CORE,
        "                if certain {",
        "                if certain || !certain {",
        ["cas_outcome_spec"],
    ),
    Mutant(
        "cas-conflict-if-condition-holds",
        "a cas reports Conflict though the record read back satisfies the condition",
        "aeneas", CORE,
        "                if condition_holds(expect, cur) {",
        "                if !condition_holds(expect, cur) {",
        ["cas_outcome_spec"],
    ),
    Mutant(
        "heartbeat-marks-release",
        "a heartbeat marks a release as pending, so the core releases unasked (issue #18)",
        "aeneas", CORE,
        "                            release: false,\n",
        "                            release: true,\n",
        ["step_release_asked"],
    ),
    Mutant(
        "guard-carries-version",
        "fence() of a holder returns the record's version (issue #18)",
        "aeneas", CORE,
        "        State::Holding { fence, .. } => Some(fence),\n",
        "        State::Holding { version, .. } => Some(version),\n",
        ["fence_spec"],
    ),
    Mutant(
        "guard-none-while-resolving",
        "fence() is None while a heartbeat is resolved (issue #18)",
        "aeneas", CORE,
        "        State::RenewResolving { fence, .. } => Some(fence),\n",
        "        State::RenewResolving { .. } => None,\n",
        ["fence_spec"],
    ),
    # Timing (lock_core::retry_delay, retry_at, give_up_at, first_heartbeat,
    # next_heartbeat), which was the driver's until issues #14-#23.
    Mutant(
        "retry-delay-uncapped",
        "a retry waits longer than the heartbeat period (issue #14)",
        "aeneas", CORE,
        "    if !has_token || doubled > cfg.poll {",
        "    if !has_token {",
        ["retry_delay_spec"],
    ),
    # The retry budget (lock_core::Budget), which was the driver's, in an
    # f64, until issue #40.
    Mutant(
        "budget-refill-short",
        "an answer refills nothing once the bucket is nearly full",
        "aeneas", CORE,
        "        let tenths = if b.tenths < 100 { b.tenths + 1 } else { 100 };",
        "        let tenths = if b.tenths < 99 { b.tenths + 1 } else { b.tenths };",
        ["budget_note_spec"],
    ),
    Mutant(
        "budget-streak-kept",
        "an answer does not end the streak of failures",
        "aeneas", CORE,
        "        Budget { tenths, streak: 0 }",
        "        Budget { tenths, streak: b.streak }",
        ["budget_note_spec"],
    ),
    Mutant(
        "budget-token-costs-eleven",
        "a retry needs eleven tenths, so ten answers do not buy one (issue #40)",
        "aeneas", CORE,
        "    b.tenths >= 10\n",
        "    b.tenths >= 11\n",
        ["has_token_spec"],
    ),
    Mutant(
        "budget-spend-short",
        "a retry spends less than a whole token",
        "aeneas", CORE,
        "            tenths: b.tenths - 10,",
        "            tenths: b.tenths - 9,",
        ["budget_spend_spec"],
    ),
    Mutant(
        "budget-full-short",
        "a new bucket holds nine tokens",
        "aeneas", CORE,
        "        tenths: 100,\n",
        "        tenths: 90,\n",
        ["budget_full_spec"],
    ),
    Mutant(
        "budget-doubles-once-more",
        "the first retry already waits twice retry_backoff",
        "aeneas", CORE,
        "        b.streak - 1\n",
        "        b.streak\n",
        ["doubled_spec"],
    ),
    Mutant(
        "retry-no-last-read",
        "a retry is put off past the last moment it could be answered (issue #20)",
        "aeneas", CORE,
        "                } else if now < last {",
        "                } else if false {",
        ["retry_at_spec"],
    ),
    Mutant(
        "retry-past-deadline",
        "a retry is sent after the deadline (P8)",
        "aeneas", CORE,
        "                } else if at <= d {",
        "                } else if true {",
        ["retry_at_spec"],
    ),
    Mutant(
        "give-up-at-lease-end",
        "the driver waits for a heartbeat until the lease, not the hold window, ends",
        "aeneas", CORE,
        "            Some(add_sat(lease_start, cfg.hold))",
        "            Some(add_sat(lease_start, cfg.lease))",
        ["give_up_at_spec"],
    ),
    Mutant(
        "first-heartbeat-from-now",
        "the first heartbeat is a period after the acquire's answer, not its send",
        "aeneas", CORE,
        "    let due = add_sat(lease_start, cfg.poll);",
        "    let due = add_sat(now, cfg.poll);",
        ["first_heartbeat_spec"],
    ),
    Mutant(
        "heartbeat-keeps-overdue-slot",
        "the heartbeat after an overdue one keeps its old slot (issue #21)",
        "aeneas", CORE,
        "    if overdue || next <= now {",
        "    if next <= now {",
        ["next_heartbeat_spec"],
    ),
    *FIELD_MUTANTS,
    Mutant(
        "acquire-reuses-fence",
        "an acquisition writes the expected version as its fence, not one more (P2's strict part)",
        "veil", MODEL,
        "  sendWrite c acq (obsVer c) (obsVer c + 1)",
        "  sendWrite c acq (obsVer c) (obsVer c)",
        ["fence_monotonic"],
    ),
    Mutant(
        "heartbeat-wrong-fence",
        "a heartbeat carries a fence other than its session's (P4)",
        "veil", MODEL,
        "  sendWrite c hb (myVer c) (myFence c)",
        "  sendWrite c hb (myVer c) (myFence c + 1)",
        ["owner_only"],
    ),
]


def git(*args: str, cwd: Path, **kw) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, **kw)


def remove_worktree(wt: Path) -> None:
    if wt.exists():
        subprocess.run(["git", "worktree", "remove", "--force", str(wt)], cwd=ROOT,
                       capture_output=True)
        shutil.rmtree(wt, ignore_errors=True)
    subprocess.run(["git", "worktree", "prune"], cwd=ROOT, capture_output=True)


def clone(src: Path, dst: Path) -> None:
    """A copy-on-write clone where the file system can (APFS, btrfs, XFS),
    so a built workspace costs no space; a plain copy where not. As
    `cow_copy` in scripts/lib.sh."""
    if not src.exists():
        sys.exit(f"{src} is missing; build it in the checkout first (see --help)")
    dst.parent.mkdir(parents=True, exist_ok=True)
    if sys.platform == "darwin":
        cmd = ["cp", "-Rc", str(src), str(dst)]
    else:
        cmd = ["cp", "-a", "--reflink=auto", str(src), str(dst)]
    subprocess.run(cmd, check=True)


def prepare_worktree(committed: bool, kinds: set[str]) -> Path:
    wt = DIR / "worktree"
    remove_worktree(wt)
    git("worktree", "add", "--detach", str(wt), "HEAD", cwd=ROOT)
    if not committed:
        diff = git("diff", "HEAD", "--binary", cwd=ROOT).stdout
        if diff:
            git("apply", "--whitespace=nowarn", cwd=wt, input=diff)
    if (ROOT / "Cargo.lock").exists():
        shutil.copy2(ROOT / "Cargo.lock", wt / "Cargo.lock")
    if kinds & {"aeneas", "refinement"}:
        clone(ROOT / "verification/aeneas/.lake", wt / "verification/aeneas/.lake")
        manifest = ROOT / "verification/aeneas/lake-manifest.json"
        shutil.copy2(manifest, wt / "verification/aeneas/lake-manifest.json")
    if kinds & {"refinement", "veil"}:
        clone(ROOT / "target/veil", wt / "target/veil")
    return wt


def declarations(path: Path) -> list[tuple[int, str]]:
    """(line, name) of each top-level declaration in a Lean file."""
    out = []
    pat = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+)?"
                     r"(theorem|lemma|def|abbrev|example|instance|structure|inductive)\b\s*(\S*)")
    for i, line in enumerate(path.read_text().splitlines(), 1):
        m = pat.match(line)
        if m:
            out.append((i, m.group(2) or m.group(1)))
    return out


def failing(log: str, base: Path) -> set[str]:
    """Names of the declarations the build log reports errors in."""
    names = set()
    cache: dict[Path, list[tuple[int, str]]] = {}
    for m in re.finditer(r"error: (\S+\.lean):(\d+):\d+:", log):
        f = (base / m.group(1)).resolve()
        if not f.exists():
            continue
        decls = cache.setdefault(f, declarations(f))
        line = int(m.group(2))
        before = [n for (l, n) in decls if l <= line]
        names.add(before[-1] if before else f.name)
    return names


def extract(wt: Path) -> str | None:
    env = dict(os.environ, LOCK_CLIENT_TOOLS=str(TOOLS))
    p = subprocess.run([str(wt / "scripts/extract-lean.sh"), "--write"], cwd=wt, env=env,
                       capture_output=True, text=True)
    return None if p.returncode == 0 else (p.stdout + p.stderr)[-2000:]


def lean_env() -> dict:
    return dict(os.environ, PATH=f"{Path.home()}/.elan/bin:{os.environ['PATH']}")


def run_aeneas(wt: Path) -> tuple[int, str, Path]:
    base = wt / "verification/aeneas"
    p = subprocess.run(["lake", "build"], cwd=base, env=lean_env(), capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr, base


def run_refinement(wt: Path) -> tuple[int, str, Path]:
    p = subprocess.run([str(wt / "scripts/check-refinement.sh")], cwd=wt, env=lean_env(),
                       capture_output=True, text=True)
    log = (wt / "target/refinement-build.log").read_text()
    return p.returncode, log, wt / "target/veil"


def run_veil(wt: Path) -> tuple[int, str]:
    """scripts/check-veil.sh's build and check, without its self-test (which
    requires the real model's nine checks)."""
    ws = wt / "target/veil"
    (ws / "Models/LockClient").mkdir(parents=True, exist_ok=True)
    shutil.copy2(wt / MODEL, ws / "Models/LockClient/Protocol.lean")
    log = ws / ".unveil/logs/Models.LockClient.Protocol.log"
    log.unlink(missing_ok=True)
    build = Path(os.environ.get("UNVEIL_SKILL", Path.home() / ".kiro/skills/unveil")) / "scripts/veil_build.py"
    py = sys.executable
    subprocess.run([py, str(wt / "scripts/memguard.py"), str(ws), "--", py, str(build), "build",
                    str(ws), "Models/LockClient/Protocol.lean", "--no-beam", "--timeout", "3600"],
                   cwd=wt, env=lean_env(), capture_output=True, text=True)
    if not log.exists():
        return 1, "no model-check log; the build failed before Veil ran"
    p = subprocess.run([py, str(wt / "scripts/veil_expect.py"), "check", str(wt / MODEL), str(log)],
                       cwd=wt, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def veil_only_run1(src: str, prop: str) -> str:
    """The model with only model check 1, expected to violate `prop`."""
    m = re.search(r"^-- 2\. ", src, re.M)
    if not m or "-- expect: no violation" not in src[:m.start()]:
        sys.exit("veil mutant: could not find model checks 1 and 2 in the model")
    head = src[:m.start()].replace("-- expect: no violation", f"-- expect: violates {prop}", 1)
    return head + "end LockProtocol\n"


def run(m: Mutant, wt: Path) -> bool:
    path = wt / m.file
    original = path.read_text()
    if original.count(m.old) != 1:
        print(f"  {m.name}: the code to mutate was not found exactly once in {m.file}")
        return False
    try:
        mutated = original.replace(m.old, m.new, 1)
        if m.kind == "veil":
            mutated = veil_only_run1(mutated, m.expect[0])
        path.write_text(mutated)
        if m.kind == "veil":
            code, out = run_veil(wt)
            if code == 0:
                print(f"  {m.name}: caught (model check 1 violates {m.expect[0]})")
                return True
            line = next((l.strip() for l in out.splitlines() if "expected" in l), out[-300:])
            print(f"  {m.name}: NOT CAUGHT as expected ({m.why}): {line}")
            return False
        err = extract(wt)
        if err:
            print(f"  {m.name}: extraction failed:\n{err}")
            return False
        code, log, base = run_aeneas(wt) if m.kind == "aeneas" else run_refinement(wt)
    finally:
        path.write_text(original)
    names = failing(log, base)
    hit = sorted(names & set(m.expect))
    if code == 0 or not names:
        print(f"  {m.name}: NOT CAUGHT ({m.why})")
        return False
    if not hit:
        print(f"  {m.name}: failed, but not in {', '.join(m.expect)}: in {', '.join(sorted(names))}")
        return False
    also = sorted(names - set(m.expect))
    extra = f"; also {', '.join(also)}" if also else ""
    print(f"  {m.name}: caught ({', '.join(hit)} fails{extra})")
    return True


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*", help="mutants to run (default: all)")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--committed", action="store_true",
                    help="mutate HEAD only, ignoring uncommitted changes")
    a = ap.parse_args()
    sys.stdout.reconfigure(line_buffering=True)
    check_field_matrix()
    if a.list:
        for m in MUTANTS:
            print(f"{m.name:24} {m.kind:10} {', '.join(m.expect):24} {m.why}")
        return 0
    unknown = set(a.names) - {m.name for m in MUTANTS}
    if unknown:
        print(f"unknown mutants: {', '.join(sorted(unknown))}", file=sys.stderr)
        return 2
    chosen = [m for m in MUTANTS if not a.names or m.name in a.names]
    DIR.mkdir(parents=True, exist_ok=True)
    lock = open(DIR / "lock", "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        print("another proof_mutants.py run is using target/proof-mutants", file=sys.stderr)
        return 1
    wt = prepare_worktree(a.committed, {m.kind for m in chosen})
    what = "HEAD" if a.committed else "HEAD plus local changes"
    print(f"{len(chosen)} mutant(s), in a worktree of {what}; each must fail where expected:")
    try:
        caught = [run(m, wt) for m in chosen]
    finally:
        remove_worktree(wt)
    if all(caught):
        print("all caught")
        return 0
    print(f"{caught.count(False)} not caught")
    return 1


if __name__ == "__main__":
    sys.exit(main())
