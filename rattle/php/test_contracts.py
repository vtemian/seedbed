import unittest

from check_contracts import ROOT, functions


class Contracts(unittest.TestCase):
    def rejects(self, file, before, after, message):
        source = (ROOT / "src" / file).read_text()
        self.assertIn(before, source)
        with self.assertRaisesRegex(ValueError, message):
            functions(source.replace(before, after, 1))

    def test_internal_totality(self):
        self.rejects("parser.rt", "#[total]\nfn cell", "fn cell", "missing #")

    def test_internal_postcondition(self):
        self.rejects("parser.rt", "    ensures { result ≡ lr.cell i }\n", "", "postcondition")

    def test_checked_precondition(self):
        self.rejects("check.rt", "    ensures run", "    requires { ⊤ }\n    ensures run", "conditional")

    def test_tokenizer_converse(self):
        self.rejects("lexer.rt", "↔ stream.Scan", "→ stream.Scan", "needs ensures grammar")

    def test_parser_alias(self):
        self.rejects("parser.rt", "specs.Program as program", "specs.Other as program", "needs ensures grammar")

    def test_file_theorem(self):
        self.rejects("check.rt", "history.Verified source.now result", "⊤", "needs ensures verified")

    def test_after_test_module(self):
        source = "#[cfg(test)]\nmod tests {\n    fn example() {}\n}\n"
        self.assertEqual(functions(source), [])
        with self.assertRaisesRegex(ValueError, "missing #"):
            functions(source + "fn extra() {}\n")
