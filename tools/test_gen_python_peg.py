import re
import unittest

from gen_python_peg import GRAMMAR, SRC, Renderer, dispatch, render
from python_peg import Rule, read_rules, required


class RattleGrammarTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = (SRC / "parser/dispatch.rt").read_text()
        cls.rules = required(read_rules(GRAMMAR / "python.gram"))
        cls.names = {rule.name for rule in cls.rules}
        cls.result = render(cls.source)

    def test_inventory(self):
        names = [r.name for r in self.rules]
        self.assertEqual(re.findall(r"^abbrev pub r_(\w+) : Rule$", self.result, re.M), names)
        routes = dispatch(self.source, self.names)
        bodies = re.findall(r"^body (.*?) = ", self.result, re.M)
        self.assertEqual(bodies, [routes[name] for name in names])
        witnesses = re.findall(r"^advancing (.*?) = refl$", self.result, re.M)
        self.assertEqual(witnesses, bodies)
        ranks = re.findall(r"^ranked (.*?) = \(refl, refl\)$", self.result, re.M)
        self.assertEqual(ranks, bodies)
        self.assertEqual(self.result.count("\n    (alternative "), 410)
        self.assertNotIn("invalid_", self.result)
        self.assertIn(f"leader {routes['name_or_attr']} = Some r_attr\n", self.result)
        self.assertNotIn(f"left {routes['name_or_attr']}", self.result)
        self.assertIn(f"left {routes['attr']} = true\n", self.result)

    def test_wrong_rule(self):
        source = self.source.replace("statement::parse_pass_stmt(", "statement::parse_break_stmt(")
        with self.assertRaisesRegex(ValueError, "PassStmt calls parse_break_stmt"):
            dispatch(source, self.names)

    def test_missing_arm(self):
        source = self.source.replace("Self::PassStmt =>", "_ =>")
        with self.assertRaisesRegex(ValueError, "unrecognized dispatch in StatementRule"):
            dispatch(source, self.names)

    def test_missing_rule(self):
        with self.assertRaisesRegex(ValueError, "dispatch differs from grammar"):
            dispatch(self.source, self.names | {"unknown"})

    def test_swapped_arguments(self):
        for call in ("rule.parse", "argument::parse_args"):
            source = self.source.replace(f"{call}(source, state, pos, budget)",
                                         f"{call}(source, state, budget, pos)", 1)
            with self.subTest(call=call), self.assertRaisesRegex(ValueError, "dispatch"):
                dispatch(source, self.names)

    def body(self, text):
        renderer = Renderer(self.names, (SRC / "token.rt").read_text(), (GRAMMAR / "Tokens").read_text())
        rule = Rule("example", "Test", False, 1, f"example: {text}")
        return " ".join(renderer.body(rule).split())

    def test_capture_shape(self):
        with self.assertRaisesRegex(ValueError, "sequence item"):
            self.body("(~)")
        self.assertEqual(self.body("((NAME)) | invalid_stmt"),
                         "(choose (alternative (group (next (atom is_Name false) end)) none))")
        self.assertEqual(self.body("~ [NAME | expression]"),
                         "(choose (alternative (group (commit (next (opt (choose "
                         "(alternative (atom is_Name false) (alternative (ref r_expression) none)))) end))) none))")

    def test_terminals(self):
        text = self.body("""'if' "match" "!" &&':' TYPE_COMMENT ENDMARKER""")
        for expected in ("(atom is_KwIf false)", '(soft (codes "match"))', "(atom is_Exclamation false)",
                         "(atom is_Colon true)", "(choose none)", "(atom is_EndOfFile false)"):
            self.assertIn(expected, text)
        with self.assertRaisesRegex(ValueError, "unexpected soft keyword"):
            self.body('"unknown"')

    def test_repeated_and_guarded(self):
        text = self.body("!';' &NAME ','.expression+ NAME? NAME* NAME+")
        for expected in ("(ahead false (atom is_Semi false))", "(ahead true (atom is_Name false))",
                         "(separated (atom is_Comma false) (ref r_expression))", "(opt (atom is_Name false))",
                         "(loop false (atom is_Name false))", "(loop true (atom is_Name false))"):
            self.assertIn(expected, text)
