#!/usr/bin/env bash
# Builds the Veil protocol model, runs its model checks, and fails unless
# every check gives the result its `-- expect:` comment states.
#
# The model is elaborated inside a private copy of the pinned Veil workspace
# (the one the Unveil skill installs, Veil commit 7277d7f05700, Lean 4.35.0),
# cloned with APFS copy-on-write into target/veil so the shared cache is never
# modified. The model sources stay in verification/veil/LockClient and are
# copied into the workspace's Models library for each build.
#
# A model-check violation is a result, not a Lean error, so the build alone
# succeeds whatever the checks find. scripts/veil_expect.py compares each
# result with its expectation: the correct protocol must pass, and each
# mutation must violate exactly the property it is meant to break.
#
#   ./scripts/check-veil.sh [Module]      default Module: Protocol
#
# Environment: VEIL_MEM_GIB (memory cap), VEIL_TIMEOUT (seconds),
# LOCK_CLIENT_VEIL (Veil workspace to clone), LOCK_CLIENT_VEIL_WS (where to
# clone it, default target/veil), UNVEIL_SKILL (where veil_build.py lives).
# scripts/check_veil_wrapper_test.py runs this script against a stub build.
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT/scripts/lib.sh"
VEIL_SRC=$(veil_src)
WS="${LOCK_CLIENT_VEIL_WS:-$ROOT/target/veil}"
BUILD="${UNVEIL_SKILL:-$HOME/.kiro/skills/unveil}/scripts/veil_build.py"
MODULE=${1:-Protocol}
LOG="$WS/.unveil/logs/Models.LockClient.$MODULE.log"

# The gate's own tests: cheap, and a broken parser would pass anything.
python3 "$ROOT/scripts/veil_expect_test.py" -q 2>&1 | tail -1

if [[ ! -f "$WS/lakefile.lean" ]]; then
  mkdir -p "$(dirname "$WS")"
  cow_copy "$VEIL_SRC" "$WS"
fi

mkdir -p "$WS/Models/LockClient"
cp "$ROOT"/verification/veil/LockClient/*.lean "$WS/Models/LockClient/"

# Never judge a stale log.
rm -f "$LOG"

# The memory guard stops the run cleanly if it outgrows VEIL_MEM_GIB
# (default 40% of physical memory) instead of exhausting the machine.
# An array, so `--mem-gib` and its value stay two arguments.
guard_args=()
if [[ -n "${VEIL_MEM_GIB:-}" ]]; then
  guard_args=(--mem-gib "$VEIL_MEM_GIB")
fi
python3 "$ROOT/scripts/memguard.py" ${guard_args[@]+"${guard_args[@]}"} "$WS" -- \
  python3 "$BUILD" build "$WS" "Models/LockClient/$MODULE.lean" --no-beam --timeout "${VEIL_TIMEOUT:-3600}"

python3 "$ROOT/scripts/veil_expect.py" check "$ROOT/verification/veil/LockClient/$MODULE.lean" "$LOG"
