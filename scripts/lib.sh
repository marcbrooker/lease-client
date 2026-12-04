# Shared by the scripts in this directory; source it, do not run it.
#
#   ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
#   source "$ROOT/scripts/lib.sh"
#
# The scripts are bash and run on Linux (x86_64, aarch64) and macOS (arm64).
# This file holds the few places the two differ.

say() { printf '%s\n' "$*"; }
err() { printf '%s\n' "$*" >&2; }

# The platform names the Unveil skill uses for its Veil workspaces, and the
# Aeneas release asset for this machine.
case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    VEIL_PLATFORM=aarch64-darwin
    AENEAS_ASSET=aeneas-macos-aarch64
    ;;
  Linux-aarch64 | Linux-arm64)
    VEIL_PLATFORM=aarch64-linux
    AENEAS_ASSET=aeneas-linux-aarch64
    ;;
  Linux-x86_64)
    VEIL_PLATFORM=x86_64-linux
    AENEAS_ASSET=aeneas-linux-x86_64
    ;;
  *)
    err "unsupported platform: $(uname -s) $(uname -m)"
    exit 1
    ;;
esac

# The pinned Veil workspace the Unveil skill installs (Veil 7277d7f05700).
# LOCK_CLIENT_VEIL overrides it.
veil_src() {
  printf '%s\n' "${LOCK_CLIENT_VEIL:-$HOME/.cache/unveil/skill/7277d7f05700-$VEIL_PLATFORM}"
}

# cow_copy SRC DST: copy a directory tree, as a copy-on-write clone where the
# file system can (APFS, btrfs, XFS with reflinks), as a plain copy where not.
cow_copy() {
  if [[ "$(uname -s)" == Darwin ]]; then
    cp -Rc "$1" "$2"
  else
    cp -a --reflink=auto "$1" "$2"
  fi
}
