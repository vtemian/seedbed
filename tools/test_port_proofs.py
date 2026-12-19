import re
import unittest
from argparse import Namespace
from graphlib import CycleError

import port_grammar
import port_proofs as port
import port_replay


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


class SpecializedProofs(unittest.TestCase):
    def test_replay_preserves_theorems_and_specifications(self):
        baseline = port.all_sources(port_grammar.grammar(port.LEAN)[0])
        replay = port_replay.sources(baseline)
        port.build_modules(replay, lambda name: None, 2)
        self.assertEqual(set(replay) - set(baseline), {"Runtime", "Proofs.Parser.KeywordStep"})
        theorem = re.compile(r"\btheorem\s+(\S+)")
        for module, text in baseline.items():
            result = replay[module]
            self.assertNotIn("import SeedbedPython.Funs", result)
            self.assertFalse(set(theorem.findall(text)) - set(theorem.findall(result)), module)
            if module.startswith("Spec."):
                self.assertEqual(result.replace("import Runtime", "import SeedbedPython.Funs"), text)
        for kind in ("pass", "break", "continue"):
            self.assertIn(f"theorem runtime_{kind} : statement.parse_{kind}_stmt =",
                          replay["Proofs.Parser.KeywordStep"])
        self.assertIn("theorem int_digits_skip", replay["Proofs.CheckInt"])

    def scope(self, **changes):
        args = Namespace(
            module=[], theorem=[], lexical=False, grammar=False, native=False, specialize=False
        )
        vars(args).update(changes)
        options = port.select_scope(args)
        return args, options

    def test_default_includes_all_proofs(self):
        args, options = self.scope()
        self.assertTrue(args.specialize)
        self.assertIn("Proofs.CheckedFileTokenize", options)
        self.assertIn("Spec.Examples", options)
        selected, _ = port_grammar.grammar(port.LEAN)
        sources = port.all_sources(selected)
        self.assertCountEqual(sources, port.modules())
        port.build_modules(sources, lambda name: None, 2)

    def test_subset_and_named_exports(self):
        args, _ = self.scope(grammar=True)
        self.assertEqual(args.module, port_grammar.MODULES)
        self.assertFalse(args.specialize)
        args, options = self.scope(module=["Proofs.Parser.Assembly"], specialize=True)
        self.assertTrue(args.specialize)
        self.assertEqual(options, ["-m", "Proofs.Parser.Assembly"])
        self.assertFalse(self.scope(native=True)[0].specialize)

    def test_missing_rule_and_dispatch_shadow(self):
        roots = {"seedbed_python.parser.dispatch.Rule.parse_total"}
        with self.assertRaises(SystemExit) as error:
            port.check_coverage(roots)
        message = str(error.exception)
        self.assertIn("seedbed_python.parser.parse_pass_stmt_spec", message)
        self.assertIn("seedbed_python.checkpass.tokenize_then_parse_checked_correct", message)
        self.assertIn("parse_total", message)


if __name__ == "__main__":
    unittest.main()
