#!/usr/bin/env bash
# Rust tests, then the Lean proofs about the Aeneas model of the core, with an
# axiom audit. Does not re-extract; run ./scripts/extract-lean.sh for that.
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT/scripts/lib.sh"
cd "$ROOT"

# scripts/check.sh has already run these when it sets VERIFY_AENEAS_SKIP_RUST.
if [[ -z "${VERIFY_AENEAS_SKIP_RUST:-}" ]]; then
  cargo fmt --all -- --check
  cargo clippy -q --workspace --all-targets -- -D warnings
  cargo test -q --workspace
fi

cd verification/aeneas
LOG="$ROOT/target/aeneas-build.log"
PATH="$HOME/.elan/bin:$PATH" lake build > "$LOG" 2>&1 || { tail -40 "$LOG"; exit 1; }
grep "depends on axioms" "$LOG" || true
if grep -q "sorryAx" "$LOG"; then
  err "a theorem depends on sorry"
  exit 1
fi
say "Aeneas proofs checked; no sorry."
