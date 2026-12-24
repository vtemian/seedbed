import unittest
from graphlib import CycleError

import gen_parser_sizes as sizes


class ParserSizes(unittest.TestCase):
    def test_same_budget_calls_use_a_lower_phase(self):
        source = """fn first(budget: usize, pos: usize) {
    let budget = descend(state, pos, budget)?;
    second(pos, budget)
}
fn second(pos: usize, budget: usize) {
    third(budget)
}
fn third(budget: usize) {
    first(budget, 0)
}
fn outside(budget: usize) {
    third(budget)
}
"""
        functions = list(sizes.definitions("parser/test", source))
        measures = list(sizes.measures(functions))
        self.assertEqual(len(measures), 3)
        self.assertEqual(list(sizes.measures(reversed(functions))), measures)
        self.assertIn("first-size budget _ = 3 * budget + 0", measures[0])
        self.assertIn("second-size _ budget = 3 * budget + 2", measures[1])
        self.assertIn("third-size budget = 3 * budget + 1", measures[2])

    def test_unbroken_recursion_is_reported(self):
        source = "fn f(budget: usize) { f(budget) }"
        with self.assertRaises(CycleError):
            list(sizes.measures(sizes.definitions("parser/test", source)))

    def test_local_helpers_and_ambiguous_names(self):
        bodies = {
            "parser-lambda-pair": ["pair", "(", ")", ".", "pair", "(", ")"],
            "parser-parameter-pair": [],
        }
        edges = sizes.dependencies(bodies)
        self.assertEqual(edges["parser-lambda-pair"], {"parser-lambda-pair"})
        bodies["parser-outside"] = ["pair", "(", ")"]
        with self.assertRaisesRegex(ValueError, "ambiguous callee"):
            sizes.dependencies(bodies)

    def test_both_recursion_groups_are_covered(self):
        text = sizes.generate(sizes.ROOT / "src")
        self.assertEqual(text.count(" = 11 * budget + "), 298)
        self.assertEqual(text.count(" = 4 * budget + "), 51)
        self.assertIn("parser-grow-size", text)
        self.assertIn("parser-compound-block_indented-size", text)
