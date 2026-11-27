#!/usr/bin/env python3
"""Runs scripts/check-veil.sh end to end against a stub Veil build, with and
without VEIL_MEM_GIB, in a scratch workspace. Run:
python3 scripts/check_veil_wrapper_test.py

The stub stands in for the skill's veil_build.py. It records its arguments
and the memory cap memguard handed it, and writes a log in which every check
of the real Protocol.lean has its expected result, so the wrapper's own gate
passes. Nothing is model-checked, and target/veil is not touched.
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

STUB = r'''
import json, os, sys
sys.path.insert(0, os.environ["STUB_SCRIPTS"])
from veil_expect import expectations
_, cmd, ws, model = sys.argv[:4]
src = open(os.path.join(ws, model)).read()
lines = []
for e in expectations(src):
    where = f"info: {model}:{e.line}:0: "
    if e.violation is None:
        lines.append(where + "✅ No violation (explored 1 states)")
    else:
        lines.append(where + f"❌ Violation: safety_failure (violates: {e.violation})")
name = model[:-len(".lean")].replace("/", ".")
logs = os.path.join(ws, ".unveil", "logs")
os.makedirs(logs, exist_ok=True)
open(os.path.join(logs, name + ".log"), "w").write("\n".join(lines) + "\n")
json.dump({"argv": sys.argv[1:], "cap": os.environ.get("UNVEIL_MEM_CAP_GIB")},
          open(os.environ["STUB_RECORD"], "w"))
'''


class Wrapper(unittest.TestCase):
    def run_wrapper(self, mem_gib):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            src = d / "veil-src"
            src.mkdir()
            (src / "lakefile.lean").write_text("-- stub workspace\n")
            skill = d / "skill" / "scripts"
            skill.mkdir(parents=True)
            (skill / "veil_build.py").write_text(STUB)
            record = d / "record.json"
            env = dict(os.environ,
                       LOCK_CLIENT_VEIL=str(src),
                       LOCK_CLIENT_VEIL_WS=str(d / "ws"),
                       UNVEIL_SKILL=str(d / "skill"),
                       STUB_SCRIPTS=str(ROOT / "scripts"),
                       STUB_RECORD=str(record))
            env.pop("VEIL_MEM_GIB", None)
            if mem_gib is not None:
                env["VEIL_MEM_GIB"] = mem_gib
            p = subprocess.run([str(ROOT / "scripts" / "check-veil.sh")], env=env,
                               capture_output=True, text=True, timeout=120)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            self.assertTrue(record.exists(), "the stub build never ran:\n" + p.stdout + p.stderr)
            return json.loads(record.read_text()), p.stdout

    def test_default_cap(self):
        rec, out = self.run_wrapper(None)
        self.assertEqual(rec["argv"][0], "build")
        self.assertEqual(rec["argv"][2], "Models/LockClient/Protocol.lean")
        self.assertIsNotNone(rec["cap"])
        self.assertIn(f"(cap {rec['cap']} GiB)", out)

    def test_mem_gib_override_reaches_memguard(self):
        rec, out = self.run_wrapper("12.8")
        self.assertEqual(rec["cap"], "12.8")
        self.assertIn("(cap 12.8 GiB)", out)
        self.assertEqual(rec["argv"][2], "Models/LockClient/Protocol.lean")


if __name__ == "__main__":
    unittest.main()
