#!/usr/bin/env bash
# Installs the pinned Charon and Aeneas binaries under target/verification-tools.
#
# Aeneas 5a392f4 is the last Aeneas commit on Lean v4.35.0, the Lean version
# Veil uses, so the Aeneas model and the Veil model can share one Lean
# environment. Charon 454586e is the commit Aeneas 5a392f4 names in its
# `charon-pin` file. Changing a pin means regenerating the Lean model and
# reviewing the diff. The tools directory is named after the pins, so a pin
# change never reuses an old binary.
set -euo pipefail

CHARON_COMMIT=454586e9b770231e66d2062993e632dfc06463e2
AENEAS_SHORT=5a392f4
AENEAS_TAG=nightly-2026.11.09-5a392f4

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT/scripts/lib.sh"
TOOLS="${LOCK_CLIENT_TOOLS:-$ROOT/target/verification-tools/aeneas-$AENEAS_SHORT}"
CHARON_DIR="$TOOLS/charon"
AENEAS_DIR="$TOOLS/aeneas"

mkdir -p "$TOOLS"

if [[ ! -d "$CHARON_DIR/.git" ]]; then
  git clone --filter=blob:none https://github.com/AeneasVerif/charon.git "$CHARON_DIR"
fi
git -C "$CHARON_DIR" fetch --quiet origin "$CHARON_COMMIT"
git -C "$CHARON_DIR" checkout --quiet --detach "$CHARON_COMMIT"
if [[ ! -x "$CHARON_DIR/bin/charon" ]]; then
  make -C "$CHARON_DIR" build-charon-rust
fi

if [[ ! -x "$AENEAS_DIR/aeneas" ]]; then
  ARCHIVE="$TOOLS/$AENEAS_ASSET.tar.gz"
  gh release download "$AENEAS_TAG" \
    --repo AeneasVerif/aeneas \
    --pattern $AENEAS_ASSET.tar.gz \
    --dir "$TOOLS" \
    --clobber
  mkdir -p "$AENEAS_DIR"
  tar -xzf "$ARCHIVE" -C "$AENEAS_DIR"
fi

if [[ "$("$AENEAS_DIR/aeneas" -version)" != *"$AENEAS_SHORT"* ]]; then
  err "unexpected Aeneas binary version"
  exit 1
fi

say "charon: $CHARON_DIR/bin/charon"
say "aeneas: $AENEAS_DIR/aeneas"
