#!/usr/bin/env python3
"""Checks the Veil model's inductive invariants, at every size.

Default: P2, P3 and P4. It builds Models/LockClient/Spec.lean, which
scripts/veil_spec.py derives from verification/veil/LockClient/Protocol.lean
(see there for exactly what changes), in the Veil workspace. That is the
module the refinement proof imports, so scripts/check-refinement.sh proves
the same invariant as part of its build and then uses it; this script is a
faster way to see which clause fails for which action. Veil checks with
cvc5 and reconstructs each proof for the Lean kernel (`veil.smt.trust
false`), about 4 minutes.

--p1: P1 and P5 as well. It builds Models/LockClient/P1.lean, the same
model with the P1 and P5 clauses added (scripts/veil_spec.py,
INVARIANTS_P1). cvc5's answers are trusted, not reconstructed:
reconstructing proofs for its verification conditions (2,736 at the time)
did not finish within two hours. About 40 minutes and 30 GiB.

  python3 scripts/check-veil-invariants.py [--p1] [--dry-run]

Exit status 0 only if every clause is proved for every action.
"""

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

from memguard import default_veil_src
sys.path.insert(0, str(Path(__file__).resolve().parent))
from memguard import default_veil_src, physical_gib  # noqa: E402
from veil_spec import spec_text  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "verification/veil/LockClient/Protocol.lean"
WS = Path(os.environ.get("LOCK_CLIENT_VEIL_WS", ROOT / "target/veil"))
VEIL_SRC = Path(os.environ.get("LOCK_CLIENT_VEIL") or default_veil_src())
BUILD = Path(os.environ.get("UNVEIL_SKILL", Path.home() / ".kiro/skills/unveil")) / "scripts/veil_build.py"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dry-run", action="store_true", help="print the derived module and stop")
    ap.add_argument("--p1", action="store_true", help="check the P1 invariant too (SMT-trusted)")
    a = ap.parse_args()
    module = "P1" if a.p1 else "Spec"
    derived = spec_text(SRC.read_text(), p1=a.p1)
    if a.dry_run:
        print(derived)
        return 0
    if not (WS / "lakefile.lean").exists():
        WS.parent.mkdir(parents=True, exist_ok=True)
        # As `cow_copy` in scripts/lib.sh: GNU cp has no -c.
        cp = ["cp", "-Rc"] if sys.platform == "darwin" else ["cp", "-a", "--reflink=auto"]
        subprocess.run([*cp, str(VEIL_SRC), str(WS)], check=True)
    target = WS / "Models/LockClient" / f"{module}.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists() or target.read_text() != derived:
        target.write_text(derived)
    log = WS / f".unveil/logs/Models.LockClient.{module}.log"
    if log.exists():
        log.unlink()
    # --keep for Spec: the refinement build imports it, so keep what was built.
    keep = [] if a.p1 else ["--keep"]
    # VEIL_MEM_GIB sets the memory guard's cap, as for scripts/check-veil.sh.
    # The default is 40% of physical memory, but the P1 module peaks near
    # 30 GiB, so for --p1 it is 75%.
    mem = os.environ.get("VEIL_MEM_GIB") or (str(round(physical_gib() * 0.75, 1)) if a.p1 else "")
    cap = ["--mem-gib", mem] if mem else []
    p = subprocess.run(
        [sys.executable, str(ROOT / "scripts/memguard.py"), *cap, str(WS), "--",
         sys.executable, str(BUILD), "build", str(WS), f"Models/LockClient/{module}.lean",
         "--no-beam", *keep, "--timeout", os.environ.get("VEIL_TIMEOUT", "3600")])
    if not log.exists():
        print("no build log; the build failed before Veil ran", file=sys.stderr)
        return 1
    text = log.read_text()
    failed = [l for l in text.splitlines()
              if "❌" in l or "💥" in l or re.search(r"\berror:", l)
              # Any result but ✅ (❓ unknown, ⏱ timeout, ...) is not a proof.
              or re.search(r" \.\.\. (?!✅)\S+$", l)
              or (not a.p1 and ("declaration uses `sorry`" in l or "Trusting SMT solver" in l))]
    proved = [l for l in text.splitlines() if "✅" in l]
    print(f"{len(proved)} verification conditions proved, {len(failed)} failed")
    for l in failed:
        print(l)
    if p.returncode != 0 or failed or not proved:
        print(f"invariants NOT proved (build exit {p.returncode}); log: {log}")
        return 1
    how = "cvc5's answers trusted" if a.p1 else "with kernel-checked proofs"
    print(f"all invariant clauses proved, {how}; log: {log}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
