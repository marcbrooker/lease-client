#!/bin/zsh
# Rust tests, then the Lean proofs about the Aeneas model of the core, with an
# axiom audit. Does not re-extract; run ./scripts/extract-lean.sh for that.
set -euo pipefail

ROOT=${0:A:h:h}
cd "$ROOT"

cargo fmt --all -- --check
cargo clippy -q --workspace --all-targets -- -D warnings
cargo test -q --workspace

cd verification/aeneas
LOG="$ROOT/target/aeneas-build.log"
PATH="$HOME/.elan/bin:$PATH" lake build > "$LOG" 2>&1 || { tail -40 "$LOG"; exit 1; }
grep "depends on axioms" "$LOG" || true
if grep -q "sorryAx" "$LOG"; then
  print -u2 "a theorem depends on sorry"
  exit 1
fi
print "Aeneas proofs checked; no sorry."
