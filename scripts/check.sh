#!/usr/bin/env bash
# One entry point for re-checking after a change. Picks the checks from what
# you changed, or runs the levels you name.
#
#   scripts/check.sh               # --auto: levels for what differs from origin/main
#   scripts/check.sh --quick       # fmt, clippy, tests, await audit   (~3 min)
#   scripts/check.sh --driver      # + simulation, model monitor, Shuttle
#   scripts/check.sh --core        # + re-extract the core, Aeneas and refinement proofs
#   scripts/check.sh --model       # + Veil model checks, the P1/P5 invariant (cvc5), refinement
#   scripts/check.sh --proofs      # Aeneas and refinement proofs, no re-extraction
#   scripts/check.sh --relation    # the monitor's relations against Relation.lean
#   scripts/check.sh --mutants     # cancellation, simulation and proof mutants (~45 min)
#   scripts/check.sh --dynamodb    # conformance against a real table (needs its env vars)
#   scripts/check.sh --dsql        # conformance against a real cluster (needs its env vars)
#   scripts/check.sh --all         # every level except the real services (~2 h)
#
# Levels combine (`--core --driver`). `--quick` runs first whenever another
# level is given, except `--proofs`, `--relation` and the conformance tests
# alone. `--dry-run` prints the steps without running them; `--base REF`
# compares against REF for `--auto`. Stops at the first failing step and
# prints a summary of every step's result and time.
#
# Environment: LOCK_SIM_SEEDS (simulation and monitor seeds for --driver,
# default 200), SHUTTLE_ITERATIONS (default 20000), and each script's own
# variables (VEIL_MEM_GIB, LOCK_CLIENT_VEIL, ...).
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT/scripts/lib.sh"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"

usage() { sed -n '2,25p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; }

# ---------------------------------------------------------------- arguments

quick=0 driver=0 core=0 model=0 proofs=0 relation=0 mutants=0 ddb=0 dsql=0
auto=1 dry=0 base=""
while [[ $# -gt 0 ]]; do
  case "$1" in --dry-run | --base | --auto) ;; *) auto=0 ;; esac
  case "$1" in
    --quick) quick=1 ;;
    --driver) driver=1 ;;
    --core) core=1 ;;
    --model) model=1 ;;
    --proofs) proofs=1 ;;
    --relation) relation=1 ;;
    --mutants) mutants=1 ;;
    --dynamodb) ddb=1 ;;
    --dsql) dsql=1 ;;
    --all) quick=1 driver=1 core=1 model=1 relation=1 mutants=1 ;;
    --auto) ;;
    --dry-run) dry=1 ;;
    --base) base="$2"; shift ;;
    -h | --help) usage; exit 0 ;;
    *) err "unknown option: $1 (see --help)"; exit 2 ;;
  esac
  shift
done

# ---------------------------------------------------------------- --auto

if [[ $auto == 1 ]]; then
  if [[ -z "$base" ]]; then
    base=$(git merge-base HEAD origin/main 2>/dev/null || git rev-parse HEAD)
  fi
  # Committed changes since the base, plus uncommitted and untracked files.
  changed=$( { git diff --name-only "$base" -- ; git ls-files --others --exclude-standard; } | sort -u)
  if [[ -z "$changed" ]]; then
    say "nothing differs from $(git rev-parse --short "$base"); running --quick"
    quick=1
  fi
  while IFS= read -r f; do
    [[ -z "$f" ]] && continue
    case "$f" in
      crates/lock-core/*) core=1 driver=1 ;;
      verification/veil/*) model=1 relation=1 driver=1 ;;
      verification/aeneas/* | verification/refinement/*) proofs=1 ;;
      verification/monitor/* | crates/lock-sim/src/monitor.rs) relation=1 driver=1 ;;
      crates/lock-client/src/client.rs | crates/lock-client/src/rt.rs | \
        crates/lock-client/src/conn_slot.rs | crates/lock-client/src/store.rs | \
        crates/lock-client/tests/shuttle.rs | crates/lock-sim/*) driver=1 ;;
      crates/lock-client/src/dynamodb.rs | crates/lock-client/src/dsql.rs | \
        crates/lock-client/src/codec.rs)
        quick=1
        backend_note=1 ;;
      *.rs | Cargo.toml | */Cargo.toml | Cargo.lock | scripts/* | .cargo/*) quick=1 ;;
    esac
  done <<< "$changed"
  if [[ -n "$changed" ]]; then
    say "changed since $(git rev-parse --short "$base"):"
    printf '  %s\n' $changed
  fi
fi

# --quick goes first whenever a level that builds Rust runs.
if [[ $driver == 1 || $core == 1 || $model == 1 || $mutants == 1 ]]; then
  quick=1
fi
# --core and --model both end in the refinement proofs.
if [[ $core == 1 || $model == 1 ]]; then
  proofs=1
fi

# ---------------------------------------------------------------- steps

names=() results=() times=()

summary() {
  [[ ${#names[@]} -eq 0 ]] && return
  say ""
  say "summary:"
  for i in "${!names[@]}"; do
    printf '  %-6s %5ss  %s\n' "${results[$i]}" "${times[$i]}" "${names[$i]}"
  done
}
trap summary EXIT

# step NAME COMMAND...: run COMMAND, record its result, stop on failure.
step() {
  local name="$1"
  shift
  if [[ $dry == 1 ]]; then
    say "would run: $name: $*"
    return
  fi
  say ""
  say "==> $name"
  local start=$SECONDS
  if "$@"; then
    names+=("$name") results+=("ok") times+=($((SECONDS - start)))
  else
    names+=("$name") results+=("FAILED") times+=($((SECONDS - start)))
    exit 1
  fi
}

# The Shuttle tests, with their per-test lines shown and the full log kept.
shuttle_tests() {
  local log="$ROOT/target/shuttle.log" rc=0
  mkdir -p "$ROOT/target"
  "$ROOT/scripts/shuttle.sh" > "$log" 2>&1 || rc=$?
  grep -E "^test |reached in|saw the session|test 4:|panicked|failing (seed|schedule)" "$log" || true
  [[ $rc == 0 ]] || say "full output: $log"
  return $rc
}

conformance_env() {
  local missing=()
  for v in "$@"; do [[ -n "${!v:-}" ]] || missing+=("$v"); done
  if [[ ${#missing[@]} -gt 0 ]]; then
    err "set ${missing[*]} first (see the README, \"Re-checking after a change\")"
    return 1
  fi
}

seeds=${LOCK_SIM_SEEDS:-200}

if [[ $quick == 1 ]]; then
  step "format" cargo fmt --all -- --check
  step "clippy, default features" cargo clippy -q --workspace --all-targets -- -D warnings
  step "clippy, all features" cargo clippy -q --workspace --all-features --all-targets -- -D warnings
  step "tests (unit, driver, cancellation, codec, simulation)" cargo test -q --workspace --all-features
  # Spec 4.1: forked workers draw their own ids, nonces and request tokens
  # (issues #11, #34). Unix only.
  step "fork examples" bash -c 'cargo run -q -p lock-sim --example fork &&
    cargo run -q -p lock-sim --example fork_tokens --features lock-client/dynamodb'
  step "await audit" python3 scripts/audit-awaits.py
  step "script self-tests" bash -c \
    'python3 scripts/audit-awaits.py --self-test && python3 scripts/veil_expect_test.py -q && python3 scripts/check_veil_wrapper_test.py && python3 scripts/check_bounds_table.py'
fi
extract() {
  local tools="${LOCK_CLIENT_TOOLS:-$ROOT/target/verification-tools/aeneas-5a392f4}"
  if [[ ! -x "$tools/charon/bin/charon" || ! -x "$tools/aeneas/aeneas" ]]; then
    err "Charon and Aeneas are not installed: run scripts/install-aeneas-tools.sh once"
    return 1
  fi
  "$ROOT/scripts/extract-lean.sh"
}

if [[ $core == 1 ]]; then
  step "re-extract the core (Charon, Aeneas)" extract
fi
if [[ $model == 1 ]]; then
  step "Veil model checks" "$ROOT/scripts/check-veil.sh"
  # The refinement takes P1 and P5 from the axiom `p1_p5_invariant`; this
  # re-establishes it for the model as it now is (issue #25).
  # One build slot: two slots of this module peak past the memory cap, and
  # it needs about 40 minutes alone, so the default hour is too tight.
  step "P1 and P5 invariant (cvc5)" env UNVEIL_BUILD_SLOTS="${UNVEIL_BUILD_SLOTS:-1}" \
    VEIL_TIMEOUT="${VEIL_TIMEOUT:-7200}" python3 scripts/check-veil-invariants.py --p1
fi
if [[ $proofs == 1 ]]; then
  step "Aeneas proofs" env VERIFY_AENEAS_SKIP_RUST=1 "$ROOT/scripts/verify-aeneas.sh"
  step "refinement proofs" "$ROOT/scripts/check-refinement.sh"
fi
if [[ $driver == 1 ]]; then
  step "simulation, $seeds seeds" env LOCK_SIM_SEEDS="$seeds" cargo test -q -p lock-sim --release
  step "Veil oracle" "$ROOT/scripts/build-veil-oracle.sh"
  step "model monitor, $seeds seeds" env LOCK_SIM_SEEDS="$seeds" \
    cargo test -q -p lock-sim --release --test monitor -- --ignored
  step "Shuttle" shuttle_tests
fi
if [[ $relation == 1 ]]; then
  step "monitor relations" "$ROOT/scripts/check-monitor-relation.sh"
fi
if [[ $mutants == 1 ]]; then
  step "cancellation mutants" python3 scripts/cancel_mutants.py
  step "simulation mutants" bash -c '"$0"/scripts/build-veil-oracle.sh && python3 "$0"/scripts/sim_mutants.py' "$ROOT"
  step "proof mutants" python3 scripts/proof_mutants.py
fi
if [[ $ddb == 1 ]]; then
  conformance_env LOCK_CLIENT_DDB_TABLE LOCK_CLIENT_DDB_RESOURCE_TABLE
  step "DynamoDB conformance" cargo test -q -p distributed-lock-client --features dynamodb \
    --test dynamodb -- --ignored
fi
if [[ $dsql == 1 ]]; then
  conformance_env LOCK_CLIENT_DSQL_ENDPOINT LOCK_CLIENT_DSQL_IAM_ARN
  step "DSQL conformance" cargo test -q -p distributed-lock-client --features dsql \
    --test dsql -- --ignored --test-threads 1
fi

if [[ ${backend_note:-0} == 1 ]]; then
  say ""
  say "A backend or the codec changed: also run the conformance tests against the"
  say "real services (scripts/check.sh --dynamodb, --dsql)."
fi
if [[ $dry == 0 ]]; then
  say ""
  say "all checks passed"
fi
