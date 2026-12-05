#!/usr/bin/env bash
# Runs the ephyra experiment.
#
#   ./run.sh                    # the properties (release build)
#   ./run.sh coverage [filter]  # instrumented: coverage of lock_core and the
#                               # coverage-guided search (FUZZ_MS, default
#                               # 120000); writes target/cov/<property>.html
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
export PATH="$HOME/.cargo/bin:$PATH"
mode="${1:-props}"
shift || true
case "$mode" in
  props)
    cargo test --release -- --nocapture "$@"
    ;;
  coverage)
    # RUSTFLAGS replaces the repository's .cargo/config.toml flags, so the
    # test hooks the client needs go here too.
    RUSTFLAGS="-C instrument-coverage --cfg distributed_lock_test_hooks" \
      LLVM_PROFILE_FILE=target/profraw/%m_%p.profraw \
      EPHYRA_COVERAGE_HTML=target/cov RUST_TEST_THREADS=1 \
      cargo test --release --features coverage --target-dir target/cov-build -- --nocapture "$@"
    ;;
  *)
    echo "usage: $0 [props|coverage] [test filter]" >&2
    exit 2
    ;;
esac
