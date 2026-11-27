#!/usr/bin/env python3
"""Golden-log tests for veil_expect.py. Run: python3 scripts/veil_expect_test.py"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from veil_expect import SpecError, compare, expectations, results  # noqa: E402

MODEL = """veil module M
#gen_spec
-- expect: no violation
#model_check compiled { client := Fin 2 }
  { a := 1 }
-- expect: violates mutual_exclusion
#model_check compiled { client := Fin 2 }
  { a := 2 }
-- expect: violates fenced_ordered
#model_check compiled { client := Fin 2 }
  { a := 3 }
end M
"""
# Command lines: 4, 7, 10.

OK = "info: Models/LockClient/P.lean:{}:0: ✅ No violation (explored 10 states)"
BAD = "info: Models/LockClient/P.lean:{}:0: ❌ Violation: safety_failure (violates: {})"


def log(*lines):
    return "\n".join(["== veil_build ==", "some noise", *lines, "  trace state lines", ""])


class Gate(unittest.TestCase):
    def verdicts(self, text, exhaustive=True):
        return compare(expectations(MODEL), results(text, "/P.lean"), exhaustive)

    def assert_all_ok(self, text):
        vs = self.verdicts(text)
        self.assertTrue(all(v.ok for v in vs), [v.note for v in vs])

    def assert_fails(self, text, note_prefix):
        vs = self.verdicts(text)
        self.assertFalse(all(v.ok for v in vs))
        self.assertTrue(any(v.note.startswith(note_prefix) for v in vs if not v.ok),
                        [v.note for v in vs])

    def test_all_match(self):
        self.assert_all_ok(log(OK.format(4), BAD.format(7, "mutual_exclusion"), BAD.format(10, "fenced_ordered")))

    def test_violation_listing_several_properties(self):
        self.assert_all_ok(log(OK.format(4), BAD.format(7, "fence_monotonic, mutual_exclusion"),
                               BAD.format(10, "fenced_ordered")))

    def test_missing_result(self):
        self.assert_fails(log(OK.format(4), BAD.format(7, "mutual_exclusion")), "MISSING")

    def test_extra_result(self):
        self.assert_fails(log(OK.format(4), BAD.format(7, "mutual_exclusion"), BAD.format(10, "fenced_ordered"),
                              OK.format(12)), "EXTRA")

    def test_duplicate_result(self):
        self.assert_fails(log(OK.format(4), OK.format(4), BAD.format(7, "mutual_exclusion"),
                              BAD.format(10, "fenced_ordered")), "DUPLICATE")

    def test_reordered_results(self):
        # The two mutation results swapped between their checks.
        self.assert_fails(log(OK.format(4), BAD.format(7, "fenced_ordered"), BAD.format(10, "mutual_exclusion")),
                          "WRONG VIOLATION")

    def test_wrong_property(self):
        self.assert_fails(log(OK.format(4), BAD.format(7, "no_spurious_loss"), BAD.format(10, "fenced_ordered")),
                          "WRONG VIOLATION")

    def test_unexpected_violation(self):
        self.assert_fails(log(BAD.format(4, "mutual_exclusion"), BAD.format(7, "mutual_exclusion"),
                              BAD.format(10, "fenced_ordered")), "UNEXPECTED VIOLATION")

    def test_missed_violation(self):
        self.assert_fails(log(OK.format(4), OK.format(7), BAD.format(10, "fenced_ordered")), "MISSED")

    def test_deadlock_is_not_a_safety_violation(self):
        self.assert_fails(log(OK.format(4), "info: Models/LockClient/P.lean:7:0: ❌ Violation: deadlock",
                              BAD.format(10, "fenced_ordered")), "WRONG VIOLATION")

    def test_results_for_another_file_are_ignored(self):
        self.assert_fails(log(OK.format(4), BAD.format(7, "mutual_exclusion"),
                              "info: Models/Other.lean:10:0: ❌ Violation: safety_failure (violates: fenced_ordered)"),
                          "MISSING")

    def test_simulation_results(self):
        sim = "info: Models/LockClient/P.lean:{}:0: ✅ No violation in 3000 traces"
        vs = self.verdicts(log(sim.format(4), sim.format(7), BAD.format(10, "fenced_ordered")), exhaustive=False)
        self.assertTrue(vs[0].ok and "not exhaustive" in vs[0].note)
        self.assertFalse(vs[1].ok)
        self.assertIn("not exhaustive", vs[1].note)

    def test_unannotated_check_is_rejected(self):
        with self.assertRaises(SpecError):
            expectations(MODEL.replace("-- expect: violates fenced_ordered\n", ""))

    def test_the_real_model_is_annotated(self):
        model = Path(__file__).resolve().parent.parent / "verification/veil/LockClient/Protocol.lean"
        exps = expectations(model.read_text())
        self.assertEqual(len(exps), 9)
        self.assertEqual([e.violation for e in exps], [
            None, "witness_no_second_session", "mutual_exclusion", "mutual_exclusion", "mutual_exclusion",
            "mutual_exclusion", "no_spurious_loss", "fenced_ordered", None])


if __name__ == "__main__":
    unittest.main()
