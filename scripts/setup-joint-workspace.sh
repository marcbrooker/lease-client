#!/usr/bin/env bash
# Turns target/veil (a copy-on-write clone of the pinned Veil workspace) into a
# joint workspace that can also import the Aeneas library, so one Lean file can
# import both the Veil protocol model and the Aeneas model of the Rust core.
#
# Veil commit 7277d7f05700 and Aeneas 5a392f4 are both on Lean v4.35.0 and pin
# the same batteries, aesop, ProofWidgets and Qq commits, so the only new
# packages are Aeneas and its own dependencies (Mathlib, plausible,
# LeanSearchClient, importGraph, Cli). Those are cloned, already built, from
# verification/aeneas/.lake/packages; run `lake build` there first.
#
# Idempotent. Nothing under ~/.cache is modified.
set -euo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT/scripts/lib.sh"
VEIL_SRC=$(veil_src)
WS="$ROOT/target/veil"
AEN="$ROOT/verification/aeneas"

if [[ ! -f "$WS/lakefile.lean" ]]; then
  mkdir -p "$ROOT/target"
  cow_copy "$VEIL_SRC" "$WS"
fi
[[ -d "$AEN/.lake/packages/mathlib" ]] || { err "build $AEN first"; exit 1; }

python3 - "$WS" "$AEN" <<'EOF'
import json, sys, pathlib
ws, aen = map(pathlib.Path, sys.argv[1:])
lf = ws / "lakefile.lean"
text = lf.read_text()
req = ('require aeneas from git "https://github.com/AeneasVerif/aeneas" '
       '@ "5a392f4b80a4d0d05abc240eb2a7fa70622a9a35" / "backends/lean"\n')
if "require aeneas" not in text:
    anchor = "require batteries"
    lf.write_text(text.replace(anchor, req + anchor, 1))
vm = json.loads((ws / "lake-manifest.json").read_text())
am = json.loads((aen / "lake-manifest.json").read_text())
have = {p["name"]: p for p in vm["packages"]}
for p in am["packages"]:
    if p["name"] in have:
        if have[p["name"]]["rev"] != p["rev"]:
            sys.exit(f"pin mismatch for {p['name']}")
        continue
    vm["packages"].append(p)
(ws / "lake-manifest.json").write_text(json.dumps(vm, indent=1) + "\n")
EOF

for pkg in aeneas mathlib plausible LeanSearchClient importGraph Cli; do
  if [[ ! -d "$WS/.lake/packages/$pkg" ]]; then
    cow_copy "$AEN/.lake/packages/$pkg" "$WS/.lake/packages/$pkg"
  fi
done

# The Aeneas model and the refinement proofs are built from the repository in
# place; nothing is copied.
if ! grep -q "lean_lib LockCore" "$WS/lakefile.lean"; then
  cat >> "$WS/lakefile.lean" <<'EOF'

-- Added by scripts/setup-joint-workspace.sh.
lean_lib LockCore where
  srcDir := "../../verification/aeneas"
  roots := #[`LockCore.Generated, `LockCore.Proofs]

lean_lib LockRefinement where
  srcDir := "../../verification/refinement"
  globs := #[.submodules `LockRefinement]
EOF
fi
say "joint workspace ready: $WS"
