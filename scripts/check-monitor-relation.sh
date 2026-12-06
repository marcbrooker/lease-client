#!/usr/bin/env bash
# Checks the model monitor's R, E and CmdR (crates/lock-sim/src/monitor.rs)
# against the definitions the refinement proof uses
# (verification/refinement/LockRefinement/Relation.lean).
#
# 1. Monitored simulation runs write samples: evaluations of the three
#    relations in the model's terms, with the monitor's verdict, and for
#    each, the same evaluation with the model view changed in one field at a
#    time (tests/monitor.rs, write_relation_samples).
# 2. verification/monitor/RelationCheck.lean evaluates the Lean definitions
#    on every sample, in the interpreter, and fails on any disagreement.
#
# Step 2 runs in the refinement's workspace, target/veil, with the module
# the refinement imports regenerated as check-refinement.sh does. Needs the
# Veil oracle (scripts/build-veil-oracle.sh). About a minute when the
# refinement is already built.
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT/scripts/lib.sh"
WS="$ROOT/target/veil"
SAMPLES="$ROOT/target/monitor-relation-samples.txt"

"$ROOT/scripts/setup-joint-workspace.sh" >/dev/null
python3 "$ROOT/scripts/veil_spec.py" "$ROOT/verification/veil/LockClient/Protocol.lean" \
  "$WS/Models/LockClient/Spec.lean"

cd "$ROOT"
# A sample file from an earlier run must not stand in for this one.
rm -f "$SAMPLES"
LOCK_SIM_RELATION_SAMPLES="$SAMPLES" cargo test -q -p lock-sim --release --test monitor \
  -- --ignored --nocapture write_relation_samples 2>&1 | grep -E "samples|panicked"
[[ -s "$SAMPLES" ]] || { err "no samples written"; exit 1; }

LOG="$ROOT/target/monitor-relation.log"
cd "$WS"
export PATH="$HOME/.elan/bin:$PATH"
lake build LockRefinement.Relation > "$LOG" 2>&1 \
  || { grep -E "error" -A10 "$LOG" | head -40; exit 1; }
LOCK_MONITOR_SAMPLES="$SAMPLES" lake env lean "$ROOT/verification/monitor/RelationCheck.lean" \
  >> "$LOG" 2>&1 || { grep -vE "remote URL|old:|new:" "$LOG" | tail -30; exit 1; }
grep -E "agree" "$LOG"
