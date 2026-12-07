#!/usr/bin/env python3
"""Checks that every proof and test the spec's "Liveness bounds and their
fault budgets" table names exists, so the table cannot point at a theorem or
test that was renamed or removed. Names ending in `_*` match a prefix; names
ending in `.rs` are files under crates/.

    python3 scripts/check_bounds_table.py
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    spec = (ROOT / "docs/spec.md").read_text()
    m = re.search(r"### Liveness bounds and their fault budgets\n(.*?)\n## ", spec, re.S)
    if not m:
        print("the bounds table is missing from docs/spec.md")
        return 1
    rows = [l for l in m.group(1).splitlines() if l.startswith("| ") and not l.startswith("| Promise")]
    names = set()
    for row in rows:
        checked = row.rstrip(" |").rsplit("|", 1)[-1]
        names |= set(re.findall(r"`([A-Za-z0-9_.*]+)`", checked))
    sources = "\n".join(p.read_text() for p in
                        [*ROOT.glob("crates/**/*.rs"), *ROOT.glob("verification/**/*.lean")]
                        if ".lake" not in p.parts and "target" not in p.parts)
    files = {p.name for p in ROOT.glob("crates/**/*.rs")}
    missing = []
    for n in sorted(names):
        if n.endswith(".rs"):
            ok = n in files
        elif n.endswith("_*"):
            ok = re.search(r"\b(fn|theorem) " + re.escape(n[:-1]), sources) is not None
        else:
            ok = re.search(r"\b(fn|theorem|def|structure) " + re.escape(n) + r"\b", sources) is not None
        if not ok:
            missing.append(n)
    if missing:
        print("named in the spec's bounds table but not found:", ", ".join(missing))
        return 1
    print(f"{len(names)} names in the bounds table, all found")
    return 0


if __name__ == "__main__":
    sys.exit(main())
