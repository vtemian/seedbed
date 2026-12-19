import unittest

import compare_proofs as compare


class ProofComparison(unittest.TestCase):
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
