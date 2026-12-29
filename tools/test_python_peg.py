import tempfile
import unittest
from pathlib import Path

from python_peg import keep, node, parse_rule, read_rules, required


class PythonPegTests(unittest.TestCase):
    def test_reachable_rules_in_source_order(self):
        source = """# Statements
stmt: file | NAME
unused: NAME
file[mod_ty] (memo):
    | unused=stmt '#' 'unused' { build(unused) } # unused
    | invalid_stmt
invalid_stmt: unused
"""
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "python.gram"
            path.write_text(source)
            rules = required(read_rules(path))

        self.assertEqual([r.name for r in rules], ["stmt", "file"])
        entry = rules[1]
        self.assertEqual((entry.section, entry.memo, entry.line), ("Statements", True, 4))
        first, invalid = parse_rule(entry)
        self.assertEqual(first, [node("name", "stmt"), node("string", "'#'"), node("string", "'unused'")])
        self.assertTrue(keep(first))
        self.assertFalse(keep(invalid))

    def test_pinned_grammar(self):
        path = Path(__file__).resolve().parents[1] / "crates/seedbed_python/grammar/python.gram"
        rules = required(read_rules(path))
        self.assertEqual(len(rules), 199)
        alternatives = [[a for a in parse_rule(rule) if keep(a)] for rule in rules]
        self.assertTrue(all(alternatives))
        self.assertEqual(sum(map(len, alternatives)), 410)
