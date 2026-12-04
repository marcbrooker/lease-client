#!/usr/bin/env bash
# Builds the Veil oracle, target/veil-oracle/ModelCheckerMain: the protocol
# model's transitions as a native program, for the simulation monitor
# (crates/lock-sim/src/monitor.rs, docs/simulation.md).
#
# The model is verification/veil/LockClient/Protocol.lean up to `#gen_spec`,
# unchanged, followed by `#gen_executable`: the executable extraction that
# `#model_check compiled` runs. verification/monitor/Oracle.lean adds the
# loop that executes labels and links the binary the way `#model_check
# compiled` does.
#
# It builds in target/veil-monitor, its own copy-on-write clone of the
# pinned Veil workspace, so it never contends with target/veil (the model
# checks and the refinement proofs). About 4 minutes and 2.5 GB the first
# time; the model module is rebuilt only when Protocol.lean changes.
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT/scripts/lib.sh"
VEIL_SRC=$(veil_src)
WS="$ROOT/target/veil-monitor"
OUT="$ROOT/target/veil-oracle"
PROTO="$ROOT/verification/veil/LockClient/Protocol.lean"

if [[ ! -f "$WS/lakefile.lean" ]]; then
  mkdir -p "$ROOT/target"
  cow_copy "$VEIL_SRC" "$WS"
fi

model="$WS/Models/LockClient/MonitorModel.lean"
mkdir -p "$(dirname "$model")"
tmp=$(mktemp)
n=$(grep -n '^#gen_spec' "$PROTO" | cut -d: -f1)
{
  say "-- GENERATED from verification/veil/LockClient/Protocol.lean (up to #gen_spec)"
  say "-- by scripts/build-veil-oracle.sh. Do not edit."
  head -n "$n" "$PROTO"
  say ""
  say "#gen_executable"
  say ""
  say "end LockProtocol"
} > "$tmp"
if ! cmp -s "$tmp" "$model"; then mv "$tmp" "$model"; else rm "$tmp"; fi
cp "$ROOT/verification/monitor/Oracle.lean" "$WS/Models/LockClient/Oracle.lean"

LOG="$ROOT/target/veil-oracle-build.log"
cd "$WS"
export PATH="$HOME/.elan/bin:$PATH"
lake build Models.LockClient.MonitorModel > "$LOG" 2>&1 \
  || { grep -E "error" -A10 "$LOG" | head -60; exit 1; }
mkdir -p "$OUT"
LOCK_MONITOR_BUILD="$OUT" lake env lean Models/LockClient/Oracle.lean >> "$LOG" 2>&1 \
  || { grep -E "error" -A10 "$LOG" | head -60; exit 1; }
if grep -q "error" "$LOG"; then grep -E "error" -A10 "$LOG" | head -60; exit 1; fi

# Smoke test: one acquisition through the model's own actions.
answer=$(printf 'init 1 2\nrun startAcquire 0;storeRead 0;recvAcquireRead 0;sendAcquire 0;storeApply 0;recvAcquire 0\nquit\n' \
  | "$OUT/ModelCheckerMain" | tail -1)
[[ "$answer" == "S 0 0 1 1 0 1 2 "*" holding 1 "* ]] \
  || { err "oracle smoke test failed: $answer"; exit 1; }
say "Veil oracle ready: $OUT/ModelCheckerMain"
