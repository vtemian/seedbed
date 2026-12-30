import re
import unittest

from gen_python_actions import SPECS, claims
from gen_python_certificates import projections, render, witnesses
from gen_python_peg import GRAMMAR, SRC, dispatch
from python_peg import read_rules, required


class PythonCertificateTests(unittest.TestCase):
    def test_inventory(self):
        names = [r.name for r in required(read_rules(GRAMMAR / "python.gram"))]
        groups = claims(SPECS)
        proofs, forward = witnesses(groups)
        self.assertEqual(set(proofs), set(names))
        self.assertEqual(len(proofs), 199)
        self.assertEqual(len(forward), 30)
        self.assertEqual(proofs["pass_stmt"], "tokens.keywords.0")
        self.assertEqual(proofs["func_type_comment"], "tokens.leaves.1")
        self.assertEqual(proofs["augassign"], "tokens.augmented")
        self.assertEqual(proofs["signed_real_number"], "checkOperator.arithmetic.10")
        self.assertEqual(proofs["annotation"], "(_, checkForward.afterToken_rules.0, forward.prefixed.0)")
        self.assertEqual(proofs["default"], "(_, checkForward.afterToken_rules.2, forward.prefixed.2)")
        source = (SRC / "parser/dispatch.rt").read_text()
        text = render(source)
        self.assertEqual((SPECS / "PythonCertificates.antt").read_text(), text)
        cases = dispatch(source, set(names))
        self.assertEqual(re.findall(r"^certified (.*?) =", text, re.M), [cases[r] for r in names])
        for r, proof in forward.items():
            self.assertIn(f"forwardBody {cases[r]} =\n    codeOf py.r_{r} {proof}\n", text)

    def test_projections(self):
        text = """pub both :
    Checked py.r_a (pair py.r_c) ×
    Checked py.r_b f
unfolding pairs
both = (refl, refl)

pub lone : Checked py.r_c g
lone = refl
"""
        self.assertEqual(projections(text, "test", "Checked", {"a", "b", "c"}),
                         {"a": "test.both.0", "b": "test.both.1", "c": "test.lone"})

    def test_missing_and_duplicate(self):
        with self.assertRaisesRegex(ValueError, "witnesses differ"):
            projections("example = Checked py.r_a f", "test", "Checked", {"a"})
        with self.assertRaisesRegex(ValueError, "duplicate"):
            projections("pub both : Exact py.r_a x × Exact py.r_a y", "test", "Exact", {"a"})
