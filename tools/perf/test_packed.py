import tempfile
import unittest
from pathlib import Path

from packed.__main__ import generate, section
from packed.direct import direct


def snapshot(root):
    return {path.relative_to(root): path.read_bytes() for path in root.rglob("*") if path.is_file()}


class Packed(unittest.TestCase):
    def test_generation_is_deterministic(self):
        with tempfile.TemporaryDirectory() as work:
            packages = [Path(work) / name for name in ("first", "second")]
            for package in packages:
                package.mkdir()
                generate(package)
            first, second = map(snapshot, packages)
            self.assertEqual(first.keys(), second.keys())
            for path, data in first.items():
                self.assertEqual(data, second[path], str(path))
            parser = first[Path("src/parser.rt")]
            self.assertIn(b"slots: [u32; 2]", parser)
            self.assertIn(b"fn promotion_preserves_both_slots_at_the_direct_bounds()", parser)
            self.assertIn(b"fn node(&self, index: usize) -> Node", first[Path("src/tree.rt")])
            tree = first[Path("src/tree.rt")]
            self.assertIn(b"pub nodes: Nodes,", tree)
            self.assertIn(b"ShortKind::ExprBinOp(left, op, right)", tree)
            self.assertNotIn(b"@UNPACK@", tree)
            lexer = first[Path("src/lexer.rt")]
            self.assertEqual(lexer.count(b"check_text(source)"), 1)
            self.assertLess(lexer.index(b"check_length(source.len())?;"), lexer.index(b"check_text(source)"))
            self.assertLess(lexer.index(b"check_text(source)"), lexer.index(b"let mut state = Lexer"))
            self.assertIn(b"Token::new(", lexer)
            self.assertIn(b"parse_batch(bytes, buffers)", first[Path("examples/projects/seedbed.rt")])
            self.assertIn(b"parse_batch(source,", first[Path("examples/tree/main.rt")])
            self.assertIn(b"seedbed_python::parse_rule(", first[Path("tests/decoded.rt")])
            self.assertIn(b"crate::decoded::parse_rule(", first[Path("tests/dispatch.rt")])

    def test_direct_writes_preserve_fields(self):
        assignment = ("let kind = NodeKind::Stmt(Stmt::Assign { value, type_comment: None, targets });\n"
                      "    finish(state, kind, start, end)")
        self.assertIn("ShortKind::StmtAssign(targets, value)", direct(assignment, 1))
        with self.assertRaises(ValueError):
            direct(assignment.replace("None", "comment"), 1)
        with self.assertRaises(ValueError):
            direct(assignment.replace("targets", "value"), 1)

    def test_section_rejects_missing_ambiguous_and_reversed_anchors(self):
        for text in ("abc", "xyz", "abcabcxyz", "xyzabc", "abcxyzxyz"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                section(text, "abc", "xyz", "new")


if __name__ == "__main__":
    unittest.main()
