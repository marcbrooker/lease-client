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

# The P1 and P5 clauses the Lean proof states must be the ones in
# scripts/veil_spec.py.
python3 "$ROOT/scripts/p1_lean.py" --check \
  || { print -u2 "LockRefinement/P1/Defs.lean is out of date: run scripts/p1_lean.py"; exit 1; }

LOG="$ROOT/target/refinement-build.log"
cd "$WS"
PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=${REFINE_THREADS:-8} lake build LockRefinement > "$LOG" 2>&1 \
  || { grep -E "^error" -A20 "$LOG" | head -80; exit 1; }
grep "depends on axioms" "$LOG" || true
if grep -q "sorryAx" "$LOG"; then
  print -u2 "a refinement theorem depends on sorry"
  exit 1
fi
# Every audited theorem may use Lean's standard three axioms and nothing
# else; in particular P1 and P5 (LockRefinement/P1) trust no solver. Lean wraps long axiom lists; join each one back onto its line first.
audit=$(awk '/depends on axioms/ { if (b != "") print b; b = $0; next }
             /^ / && b != "" { b = b $0; next }
             { if (b != "") print b; b = "" }
             END { if (b != "") print b }' "$LOG")
if [[ -z "$audit" ]]; then
  print -u2 "no axiom audit in the build log"
  exit 1
fi
extra=$(print -r -- "$audit" | sed -E 's/.*depends on axioms: \[//; s/\].*//' | tr ',' '\n' |
  sed -E 's/^ +//; s/ +$//' | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [[ -n "$extra" ]]; then
  print -u2 "a refinement theorem depends on a non-standard axiom: ${extra//$'\n'/, }"
  exit 1
fi
print "refinement proofs checked; no sorry, standard axioms only."
