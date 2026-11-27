#!/bin/zsh
# Builds the refinement proofs that relate the Aeneas model of the Rust core
# to the Veil protocol model, in the joint workspace (target/veil).
#
# The Veil model is imported as `Models.LockClient.Spec`, which
# scripts/veil_spec.py derives from verification/veil/LockClient/Protocol.lean:
# the module part, up to and including `#gen_spec`, with the model checks
# dropped so importing it runs no search, and with the inductive invariant for
# P2 and P3, whose proofs Veil reconstructs for the Lean kernel. Everything
# else is built from the repository in place.
set -euo pipefail

ROOT=${0:A:h:h}
WS="$ROOT/target/veil"
"$ROOT/scripts/setup-joint-workspace.sh" >/dev/null

python3 "$ROOT/scripts/veil_spec.py" "$ROOT/verification/veil/LockClient/Protocol.lean" \
  "$WS/Models/LockClient/Spec.lean"

LOG="$ROOT/target/refinement-build.log"
cd "$WS"
PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=${REFINE_THREADS:-8} lake build LockRefinement > "$LOG" 2>&1 \
  || { grep -E "^error" -A20 "$LOG" | head -80; exit 1; }
grep "depends on axioms" "$LOG" || true
if grep -q "sorryAx" "$LOG"; then
  print -u2 "a refinement theorem depends on sorry"
  exit 1
fi
print "refinement proofs checked; no sorry."
