#!/usr/bin/env python3
"""Run the Veil protocol model on instances of a chosen size.

`scripts/check-veil.sh` runs the nine standard checks on the instance in
verification/veil/LockClient/Protocol.lean. This script generates a copy of
the model with other bounds and the runs you choose, builds it in the Veil
workspace (target/veil), and leaves Protocol.lean alone.

Sizes (explicit --clients/--time/--versions/--writes override them):

  small     2 clients, time 3, versions 2, 2 writes   default; a laptop
  standard  2 clients, time 3, versions 2, 3 writes   the check-veil.sh instance
  large     2 clients, time 4, versions 3, 4 writes   heartbeat-then-steal reachable;
                                                      did not fit in 36 GB
  xlarge    3 clients, time 4, versions 3, 4 writes   much bigger again

A memory watchdog kills the build and the model checker if together they use
more than --mem-gib (default 40% of physical memory), so an instance that is
too big fails cleanly instead of exhausting the machine. On a bigger machine,
raise --mem-gib.

Examples:

  scripts/check-veil-deep.py                                 # small, correct + timing-free
  scripts/check-veil-deep.py --size standard --runs all      # all nine, standard instance
  scripts/check-veil-deep.py --size large --mem-gib 200      # on a big machine
  scripts/check-veil-deep.py --size large --max-depth 20     # depth-bounded (not exhaustive)
  scripts/check-veil-deep.py --size xlarge --simulate --traces 20000   # random walks

A depth-bounded or simulated run that reports no violation says nothing
about deeper or unsampled behaviour.
"""


import argparse
import os
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from memguard import Watchdog, default_veil_src, physical_gib  # noqa: E402
import veil_expect  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
MODEL = ROOT / "verification/veil/LockClient/Protocol.lean"
VEIL_SRC = Path(os.environ.get("LOCK_CLIENT_VEIL") or default_veil_src())
WS = ROOT / "target/veil"
BUILD = Path(os.environ.get("UNVEIL_SKILL", Path.home() / ".kiro/skills/unveil")) / "scripts/veil_build.py"

SIZES = {
    "small": dict(clients=2, time=3, versions=2, writes=2),
    "standard": dict(clients=2, time=3, versions=2, writes=3),
    "large": dict(clients=2, time=4, versions=3, writes=4),
    "xlarge": dict(clients=3, time=4, versions=3, writes=4),
}


CORRECT = dict(stampAtSend=True, waitFromReceive=True, resolveByWriter=True,
               checkWriterOnConflict=True, fencedLocksRow=True, sdkRetries=True,
               fencing=True, witness=False, checkMutex=True)

# name -> (description, expected result, theory overrides). Mirrors the nine
# runs in Protocol.lean.
RUNS = {
    "correct": ("correct protocol, all faults on", "no violation", {}),
    "witness": ("non-vacuity: a second session acquires", "violates witness_no_second_session",
                dict(fencing=False, witness=True)),
    "hold-eq": ("holdMax = waitMin", "violates mutual_exclusion",
                dict(holdMax="WAIT", sdkRetries=False, fencing=False)),
    "stamp-response": ("lease from response time", "violates mutual_exclusion",
                       dict(stampAtSend=False, sdkRetries=False, fencing=False)),
    "wait-send": ("waiter timer from read send time", "violates mutual_exclusion",
                  dict(waitFromReceive=False, sdkRetries=False, fencing=False)),
    "latest-request": ("after Unknown, lease from the latest request", "violates mutual_exclusion",
                       dict(resolveByWriter=False, sdkRetries=False, fencing=False)),
    "sdk-naive": ("SDK retries, conflict taken at face value", "violates no_spurious_loss",
                  dict(checkWriterOnConflict=False, fencing=False)),
    "dsql-read": ("DSQL fenced transaction only reads the lock row", "violates fenced_ordered",
                  dict(fencedLocksRow=False, sdkRetries=False)),
    "timing-free": ("waiters steal at once (waitMin = 0), P1 off", "no violation",
                    dict(waitMin=0, checkMutex=False)),
}


def lean(v):
    return "true" if v is True else "false" if v is False else str(v)


def theory(args, overrides):
    t = dict(holdMax=args.hold, waitMin=args.wait, maxTime=args.time, maxVer=args.versions,
             maxNonce=args.writes + 1)
    t.update(CORRECT)
    t.update(overrides)
    if t["holdMax"] == "WAIT":
        t["holdMax"] = t["waitMin"]
    return ", ".join(f"{k} := {lean(v)}" for k, v in t.items())


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--size", choices=list(SIZES), default="small", help="instance size (default small)")
    p.add_argument("--clients", type=int, help="override the size's client count")
    p.add_argument("--time", type=int, help="override maxTime: ticks of real time")
    p.add_argument("--versions", type=int, help="override maxVer: record versions")
    p.add_argument("--writes", type=int, help="override the writes sent per run")
    p.add_argument("--mem-gib", type=float, default=round(physical_gib() * 0.4, 1),
                   help="kill the run above this much memory (default 40%% of RAM)")
    p.add_argument("--hold", type=int, default=1, help="holdMax (default 1)")
    p.add_argument("--wait", type=int, default=2, help="waitMin (default 2; must exceed --hold)")
    p.add_argument("--runs", default="correct,timing-free",
                   help="comma-separated: " + ", ".join(RUNS) + ", or all (default correct,timing-free)")
    p.add_argument("--max-depth", type=int, default=0, help="bound the search depth (0: exhaustive)")
    p.add_argument("--simulate", action="store_true", help="random walks instead of exhaustive search")
    p.add_argument("--traces", type=int, default=5000)
    p.add_argument("--steps", type=int, default=100)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--timeout", type=int, default=7200, help="seconds before the build is killed")
    p.add_argument("--dry-run", action="store_true", help="write the module and print it; do not build")
    args = p.parse_args()
    for k, v in SIZES[args.size].items():
        if getattr(args, k) is None:
            setattr(args, k, v)

    names = list(RUNS) if args.runs == "all" else [r.strip() for r in args.runs.split(",") if r.strip()]
    unknown = [n for n in names if n not in RUNS]
    if unknown:
        sys.exit(f"unknown runs: {unknown}; choose from {list(RUNS)}")
    if args.hold >= args.wait and "correct" in names:
        print(f"note: --hold {args.hold} >= --wait {args.wait}, so the correct run should fail",
              file=sys.stderr)

    src = MODEL.read_text()
    cut = src.index("#gen_spec") + len("#gen_spec")
    out = [f"-- GENERATED by scripts/check-veil-deep.py from {MODEL.relative_to(ROOT)}. Do not edit.",
           f"-- {' '.join(sys.argv[1:]) or '(defaults)'}", src[:cut], ""]
    for n in names:
        desc, expect, over = RUNS[n]
        out.append(f"-- {n}: {desc}")
        out.append(f"-- expect: {expect}")
        inst = f"{{ client := Fin {args.clients} }}\n  {{ {theory(args, over)} }}"
        if args.simulate:
            out.append(f"#simulate {inst}\n  (numTraces := {args.traces}) (maxSteps := {args.steps}) "
                       f"(seed := {args.seed})")
        # `compiled`: one search, in the compiled checker. The default mode
        # also runs an interpreted search in Lean at the same time, which
        # roughly doubles memory.
        elif args.max_depth:
            out.append(f"#model_check compiled {inst}\n  (maxDepth := {args.max_depth})")
        else:
            out.append(f"#model_check compiled {inst}")
        out.append("")
    out.append("end LockProtocol\n")
    text = "\n".join(out)

    if not (WS / "lakefile.lean").exists():
        WS.parent.mkdir(parents=True, exist_ok=True)
        # As `cow_copy` in scripts/lib.sh: GNU cp has no -c.
        cp = ["cp", "-Rc"] if sys.platform == "darwin" else ["cp", "-a", "--reflink=auto"]
        subprocess.run([*cp, str(VEIL_SRC), str(WS)], check=True)
    dest = WS / "Models/LockClient/Deep.lean"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(text)
    if args.dry_run:
        print(text[text.index("#gen_spec"):])
        return

    print(f"instance: {args.clients} clients, time <= {args.time}, versions <= {args.versions}, "
          f"{args.writes} writes; memory cap {args.mem_gib} GiB")
    print("runs, in order:")
    for n in names:
        print(f"  {n}: {RUNS[n][0]} -> expected {RUNS[n][1]}")
    sys.stdout.flush()
    (WS / ".unveil/logs/Models.LockClient.Deep.log").unlink(missing_ok=True)
    dog = Watchdog(args.mem_gib, WS)
    dog.start()
    env = dict(os.environ, UNVEIL_MEM_CAP_GIB=str(args.mem_gib))
    started = time.time()
    r = subprocess.run([sys.executable, str(BUILD), "build", str(WS), "Models/LockClient/Deep.lean",
                        "--no-beam", "--timeout", str(args.timeout)], env=env)
    dog.stop.set()
    print(f"\nelapsed {time.time() - started:.0f} s, peak memory {dog.peak_kib / 2**20:.1f} GiB")
    if dog.tripped:
        print(f"STOPPED: the run passed the {args.mem_gib} GiB memory cap. This instance needs a "
              f"bigger machine (raise --mem-gib there), or try --max-depth or --simulate.")
        sys.exit(2)
    log = WS / ".unveil/logs/Models.LockClient.Deep.log"
    if r.returncode != 0 or not log.exists():
        print(f"\nthe build failed (exit {r.returncode}); see {log}")
        sys.exit(1)
    exps = veil_expect.expectations(text)
    res = veil_expect.results(log.read_text(), "/Deep.lean")
    exhaustive = not args.simulate and not args.max_depth
    print("\nresults:")
    ok = veil_expect.report(veil_expect.compare(exps, res, exhaustive), names)
    print(f"\ntraces: {WS}/.unveil/logs/Models.LockClient.Deep.traces.json")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
