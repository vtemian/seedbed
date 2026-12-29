import tempfile
import unittest
from pathlib import Path

from python_peg import advancing, keep, node, parse_rule, ranks, read_rules, recursion_leaders, required, token_kinds

ROOT = Path(__file__).resolve().parents[1]
GRAMMAR = ROOT / "crates/seedbed_python/grammar"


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
        rules = required(read_rules(GRAMMAR / "python.gram"))
        self.assertEqual(len(rules), 199)
        alternatives = [[a for a in parse_rule(rule) if keep(a)] for rule in rules]
        self.assertTrue(all(alternatives))
        self.assertEqual(sum(map(len, alternatives)), 410)

    def test_seeded_calls(self):
        every = read_rules(GRAMMAR / "python.gram")
        rules = required(every)
        chosen = recursion_leaders(every)
        direct = ("dotted_name", "attr", "bitwise_or", "bitwise_xor", "bitwise_and",
                  "shift_expr", "sum", "term", "primary", "t_primary")
        expected = {name: name for name in direct}
        expected["name_or_attr"] = "attr"
        self.assertEqual(chosen, expected)
        order = ranks(rules, chosen)
        self.assertEqual(order["name_or_attr", True], 0)
        self.assertLess(order["attr", True], order["name_or_attr", False])
        self.assertEqual(advancing(rules), {rule.name for rule in rules})
        with self.assertRaisesRegex(ValueError, "without a seed"):
            ranks(rules, {})

    def test_rattle_terminals(self):
        kinds = (ROOT / "rattle/python/src/token.rt").read_text()
        spellings, names = token_kinds(kinds, (GRAMMAR / "Tokens").read_text())
        self.assertEqual(names["ENDMARKER"], "EndOfFile")
        self.assertEqual(names["TSTRING_MIDDLE"], "TstringMiddle")
        self.assertEqual(spellings[">>="], "RightShiftEqual")
        self.assertEqual(spellings["!"], "Exclamation")
        self.assertEqual(spellings["and"], "KwAnd")
        self.assertEqual(spellings["None"], "KwNone")
        self.assertNotIn("none", spellings)
        self.assertNotIn("match", spellings)
