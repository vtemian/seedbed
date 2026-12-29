import re
import tempfile
import unittest
from pathlib import Path

import check_grammar
import port_examples
import port_grammar
import port_proofs


class ProofExamples(unittest.TestCase):
    def test_python_checks_and_export_use_the_same_lean_files(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            lean = root / "lean"
            for prefix in ("Spec", "Proofs"):
                for module in ("PHP", "PHP/File", "TypeScript", "TypeScript/File", "Parser/File", "PHPName"):
                    path = lean / prefix / f"{module}.lean"
                    path.parent.mkdir(parents=True, exist_ok=True)
                    name = module.replace("/", "_")
                    path.write_text(f"namespace {prefix}.{name}\nexample : True := by trivial\n"
                                    f"theorem {name} : True := by trivial\nend {prefix}.{name}\n")
            self.assertEqual(check_grammar.python_theorems(lean / "Proofs"), {"Parser_File", "PHPName"})
            self.assertEqual(set(port_examples.inventory(lean)), {"Spec.Parser.File", "Spec.PHPName"})
            self.assertEqual(set(port_proofs.proof_sources(root)), {
                "lean/Spec/Parser/File.lean", "lean/Spec/PHPName.lean",
                "lean/Proofs/Parser/File.lean", "lean/Proofs/PHPName.lean",
            })

    def test_keep_the_original_statements(self):
        text = '''namespace Spec.Lexical.Examples

example : identifiers (utf8_text "蛇") 0 = .ok ⟨.Name, 0, 3⟩ := by decide +kernel
example : True := by trivial

end Spec.Lexical.Examples
'''
        result, names = port_examples.named("Spec.Lexical.Examples", text)
        self.assertEqual(names, ["Spec.Lexical.Examples.case_Examples_1", "Spec.Lexical.Examples.case_Examples_2"])
        rewrite = "rw [utf8_text, String.toList_ofList]; "
        self.assertEqual(result.count(rewrite), 1)
        restored = re.sub(r"theorem case_Examples_\d+", "example", result.replace(rewrite, ""))
        self.assertEqual(restored, text)

    def test_all_examples_must_reach_the_draft(self):
        lean = port_proofs.LEAN
        examples = port_examples.inventory(lean)
        roots = {name for names in examples.values() for name in names}
        self.assertEqual(len(roots), 472)
        port_proofs.check_examples(roots, [])
        with self.assertRaisesRegex(SystemExit, "case_TokenExamples_35"):
            port_proofs.check_examples(roots - {"Spec.Lexical.Examples.case_TokenExamples_35"}, [])
        sources = port_proofs.all_sources(port_grammar.grammar(lean)[0])
        for module, text in sources.items():
            self.assertIsNone(port_examples.EXAMPLE.search(text), module)
            for name in examples.get(module, []):
                self.assertIn(f"theorem {name.split('.')[-1]} :", text)
        self.assertIn(".ok ⟨MAX_COLUMN + 1, MAX_COLUMN + 1⟩ := by\n  rfl",
                      sources["Spec.Lexical.TokenExamples"])

    def test_refuse_ambiguous_names(self):
        for text in ("example : True := trivial", "namespace A\nnamespace B\nexample : True := trivial"):
            with self.assertRaisesRegex(ValueError, "namespace"):
                port_examples.named("Spec.Examples", text)

    def test_keep_both_proofs_under_distinct_names(self):
        roots = port_proofs.required_proofs()
        pairs = list(port_examples.pairs())
        self.assertEqual(len(pairs), 2)
        roots.update(name for pair in pairs for name in pair)
        port_proofs.check_full_export(roots)
        for pair in pairs:
            for name in pair:
                with self.assertRaisesRegex(SystemExit, name):
                    port_proofs.check_full_export(roots - {name})
        for module, (_, local) in port_examples.REPEATED.items():
            path = port_proofs.LEAN.joinpath(*module.split(".")).with_suffix(".lean")
            source = path.read_text()
            separated = port_examples.separate(module, source)
            self.assertEqual(separated.replace(f"private theorem {local} ", f"theorem {local} "), source)
            with self.assertRaises(ValueError):
                port_examples.separate(module, separated)
