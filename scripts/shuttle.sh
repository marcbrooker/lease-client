#!/usr/bin/env bash
# Runs the Shuttle tests (crates/lock-client/tests/shuttle.rs): the client's
# own concurrency (callers on several tasks, the holder task, the store, the
# DSQL connection slot) under Shuttle's random and PCT schedulers.
#
# They need the Shuttle build of the client (`--cfg shuttle`, see
# crates/lock-client/src/rt.rs), which goes in its own target directory so it
# never invalidates the normal build. RUSTFLAGS replaces .cargo/config.toml's
# flags, so the test hooks are turned on here too.
#
#   scripts/shuttle.sh [test name filter]
#
# Environment: SHUTTLE_ITERATIONS (per scheduler, per test; default 20000
# here), SHUTTLE_REPLAY (a failing schedule, with a test name filter).
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT/scripts/lib.sh"

export RUSTFLAGS="--cfg distributed_lock_test_hooks --cfg shuttle"
export SHUTTLE_ITERATIONS="${SHUTTLE_ITERATIONS:-20000}"
cd "$ROOT"
cargo test --release -p distributed-lock-client --target-dir "$ROOT/target/shuttle" \
  --test shuttle -- --nocapture "$@"
