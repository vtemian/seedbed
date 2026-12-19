import unittest
from graphlib import CycleError

import port_grammar
import port_proofs as port


class ProofImports(unittest.TestCase):
    def test_build_dependencies_first(self):
        modules = {
            "Proofs.Result": "import Proofs.Left\nimport Proofs.Right",
            "Proofs.Right": "import Spec.Shared",
            "Proofs.Left": "import Spec.Shared",
            "Spec.Shared": "import Aeneas\nimport SeedbedPython.Types",
        }
        done = []
        port.build_modules(modules, done.append, 2)
        self.assertEqual(done[0], "Spec.Shared")
        self.assertCountEqual(done[1:3], ["Proofs.Left", "Proofs.Right"])
        self.assertEqual(done[3:], ["Proofs.Result"])

    def test_no_fallback_to_original_module(self):
        for line in ("import Spec.Missing", "  public import Aeneas Spec.Missing"):
            with self.assertRaisesRegex(ValueError, "Spec.Missing"):
                port.build_order({"Proofs.Done": line})

    def test_cycle(self):
        with self.assertRaises(CycleError):
            port.build_order({"Spec.A": "import Spec.B", "Spec.B": "import Spec.A"})

    def test_failed_proof_stops_dependents(self):
        modules = {"Proofs.Later": "import Proofs.Early", "Proofs.Early": ""}

        def fail(name):
            self.assertEqual(name, "Proofs.Early")
            raise RuntimeError("failed proof")

        with self.assertRaisesRegex(RuntimeError, "failed proof"):
            port.build_modules(modules, fail, 2)

    def test_grammar_closes_over_its_imports(self):
        modules, _ = port_grammar.grammar(port.LEAN)
        done = []
        port.build_modules(modules, done.append, 2)
        self.assertCountEqual(done, port_grammar.MODULES)


if __name__ == "__main__":
    unittest.main()
