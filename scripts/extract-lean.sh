#!/usr/bin/env bash
# Extracts the sans-IO core to Lean with Charon and Aeneas, and requires the
# result to match the checked-in model byte for byte. Pass --write to accept a
# new model, then review its diff.
#
# Run ./scripts/install-aeneas-tools.sh first.
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT/scripts/lib.sh"
TOOLS="${LOCK_CLIENT_TOOLS:-$ROOT/target/verification-tools/aeneas-5a392f4}"
CHARON="$TOOLS/charon/bin/charon"
AENEAS="$TOOLS/aeneas/aeneas"
GENERATED_DIR="$ROOT/target/aeneas-generated"
EXPECTED="$ROOT/verification/aeneas/LockCore/Generated.lean"
ACTUAL="$GENERATED_DIR/LockCore.lean"

mkdir -p "$GENERATED_DIR"

# A stale build can hide a cfg change from Charon.
cargo clean -q -p distributed-lock-core --manifest-path "$ROOT/Cargo.toml"
(
  cd "$ROOT/crates/lock-core"
  "$CHARON" cargo --preset=aeneas --rustc-arg=--cfg=charon \
    --dest-file "$ROOT/target/lock_core.llbc" -- --lib
)

"$AENEAS" \
  -backend lean \
  -namespace LockCore \
  -warnings-as-errors \
  -abort-on-error \
  -dest "$GENERATED_DIR" \
  "$ROOT/target/lock_core.llbc"

if [[ ${1:-} == --write ]]; then
  mkdir -p "$(dirname "$EXPECTED")"
  cp "$ACTUAL" "$EXPECTED"
  say "updated $EXPECTED"
else
  diff -u "$EXPECTED" "$ACTUAL"
  say "Aeneas extraction matches $EXPECTED"
fi
