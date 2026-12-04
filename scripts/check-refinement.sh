#!/usr/bin/env bash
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

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT/scripts/lib.sh"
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
  err "a refinement theorem depends on sorry"
  exit 1
fi
# The cvc5-checked P1 and P5 invariant is an axiom (Trusted.lean); only the
# theorems that state they trust it may use it.
trusted="'LockRefinement\.(run_mutex|run_no_spurious_loss|multiRun_mutex|multiRun_no_spurious_loss|drun_mutex|drun_no_spurious_loss)'"
# Lean wraps long axiom lists; join each one back onto its line first.
audit=$(awk '/depends on axioms/ { if (b != "") print b; b = $0; next }
             /^ / && b != "" { b = b $0; next }
             { if (b != "") print b; b = "" }
             END { if (b != "") print b }' "$LOG")
if printf '%s\n' "$audit" | grep "p1_p5_invariant" | grep -vqE "$trusted"; then
  err "a refinement theorem outside Trusted.lean depends on p1_p5_invariant"
  exit 1
fi
say "refinement proofs checked; no sorry."
