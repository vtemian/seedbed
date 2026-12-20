import json
import tempfile
import unittest
from pathlib import Path

import compare_proofs as compare


class ProofComparison(unittest.TestCase):
    def test_namespace_and_private_names(self):
        names = compare.declared("Proofs.Check", """namespace Outer
namespace Inner
@[simp] theorem one : True := by trivial
end Inner
section
private theorem A.two : True := by trivial
end
lemma three
    : True := by trivial
end Outer""")
        self.assertEqual(list(names), ["Outer.Inner.one", "_private.Proofs.Check.0.Outer.A.two", "Outer.three"])
        with self.assertRaises(ValueError):
            list(compare.declared("Proofs.Check", "protected theorem hidden : True := by trivial"))

    def test_every_helper_must_be_a_theorem_in_its_own_module(self):
        expected = {"N.helper": {"Proofs.Check"}}
        row = dict(kind="thm", lean="N.helper", term="proof", sig="claim")
        with tempfile.TemporaryDirectory() as work:
            draft = Path(work)
            path = draft / "Proofs.Check.jsonl"

            def read(*rows):
                header = {"module": path.stem}
                path.write_text("".join(json.dumps(r) + "\n" for r in [header, *rows]))
                return compare.statements(draft, False, expected, set())

            self.assertEqual(read(row), {})
            for bad in (dict(kind="def"), dict(term=""), dict(sig="")):
                with self.assertRaises(ValueError):
                    read(row | bad)
            with self.assertRaises(ValueError):
                read(row, row)
            with self.assertRaises(SystemExit):
                read(dict(row, lean="Other.helper"))
            expected["N.helper"] = {"Proofs.Other"}
            with self.assertRaises(ValueError):
                read(row)

    def setUp(self):
        self.row = dict(lean=compare.TEXT, term="proof",
                        sig="text_is_eq : (text_is source range word) = Spec-text_is",
                        uses=[["text_is", compare.FUNS], ["Spec-text_is", "ml.Spec.Checks"]])

    def test_only_the_shared_helper_is_renamed(self):
        left = compare.statement(self.row, True)
        right = dict(self.row, sig="text_is_eq : (same_text source range word) = Spec-text_is",
                     uses=[["same_text", compare.FUNS + "Part002"], ["Spec-text_is", "ml.Spec.Checks"]])
        self.assertEqual(left, compare.statement(right, False))
        for changed in ("word range source", "source range word extra"):
            altered = dict(right, sig=right["sig"].replace("source range word", changed))
            self.assertNotEqual(left, compare.statement(altered, False))
        altered = dict(right, uses=[["same_text", "ml.Other"], right["uses"][1]])
        self.assertNotEqual(left, compare.statement(altered, False))
        self.assertNotEqual(left, compare.statement(dict(right, sig="True"), False))

    def test_no_missing_terms_or_aliases(self):
        for changes in ({"term": ""}, {"sig": ""}, {"uses": []}, {"sig": "(text_is x y z)"}):
            with self.assertRaises(ValueError):
                compare.statement(dict(self.row, **changes), True)
        unrelated = dict(self.row, lean="seedbed_python.other")
        self.assertEqual(compare.statement(unrelated, True), compare.statement(unrelated, False))
