import tempfile
import unittest
from pathlib import Path

from reference import SOURCES, alternatives, chapters, check_snapshot, productions


def rule(name, rhs):
    return f'<span class="grammar-text grammar-production" id="grammar-summary-{name}">{name}</span> → {rhs}</p>'


class ReferenceTests(unittest.TestCase):
    def test_pinned_inventory_includes_top_level_and_nested_choices(self):
        data = SOURCES.read_bytes()
        check_snapshot(data)
        with self.assertRaises(ValueError):
            check_snapshot(data[:-1])
        rows = [line.split("\t") for line in data.decode().splitlines()[1:]]
        by_id = {row[0]: row for row in rows}
        self.assertEqual(len(by_id), len(rows))
        self.assertEqual(len({name.split(".")[0] for name in by_id}), 343)
        self.assertEqual(sum(name.count(".") == 1 for name in by_id), 700)
        self.assertEqual(sum(name.count(".") == 2 for name in by_id), 188)
        self.assertEqual(by_id["Function.g1.1"][3], "BlockExpression")
        self.assertEqual(by_id["Function.g1.2"][4], '[";"]')
        self.assertEqual(by_id["PUNCTUATION.50"][4], '["|"]')

    def test_literal_operators_and_qualifiers_are_not_choices(self):
        pieces = [f'<span class="grammar-literal">{s}</span>' for s in ("|", "||", "(", ")")]
        pieces.append('Name<sub class="grammar-text">except <code>|</code></sub>')
        self.assertEqual(alternatives("|".join(pieces)), [(str(i), s) for i, s in enumerate(pieces, 1)])

    def test_group_ids_follow_opening_parentheses(self):
        rhs = "A (B (C|D)|E) (F) (G|H)<sup>?</sup>"
        self.assertEqual(alternatives(rhs + "|I"), [
            ("1", rhs), ("2", "I"), ("g1.1", "B (C|D)"), ("g1.2", "E"),
            ("g2.1", "C"), ("g2.2", "D"), ("g4.1", "G"), ("g4.2", "H"),
        ])

    def test_invalid_choices_stop_generation(self):
        comment = '<span class="grammar-comment">// empty</span>'
        for rhs in ("A|", "|A", "A|<br>|B", "A (B|C", "A)", "A (B|)", "A ()", f"A|{comment}"):
            with self.subTest(rhs=rhs), self.assertRaises(ValueError):
                alternatives(rhs)

    def test_every_production_has_a_section_and_all_references_resolve(self):
        section = '<h2 id="items-summary">'
        first = rule("Item", '<a href="#grammar-summary-Name">Name</a>')
        second = rule("Name", "X")
        self.assertEqual(productions(section + first + second)["Name"], ("items", "X"))
        broken = first.replace("#grammar-summary-Name", "#grammar-summary-Not-Here")
        for summary in (section + first, section + second + second, second, section + broken):
            with self.subTest(summary=summary), self.assertRaises(ValueError):
                productions(summary)

    def test_unique_definition_across_chapters(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            source = '<span class="grammar-text grammar-production" id="grammar-Function">'
            (root / "print.html").write_text(source)
            (root / "items").mkdir()
            (root / "items/functions.html").write_text(source)
            self.assertEqual(chapters(root), {"Function": "items/functions.html#grammar-Function"})
            (root / "second.html").write_text(source)
            with self.assertRaises(ValueError):
                chapters(root)
