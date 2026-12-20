import re
import unittest

import port_examples
import port_grammar
import port_proofs


class ProofExamples(unittest.TestCase):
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
