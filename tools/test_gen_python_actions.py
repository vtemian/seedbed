import re
import tempfile
import unittest
from pathlib import Path

from gen_python_actions import SPECS, claims, owners, render
from gen_python_peg import GRAMMAR, SRC, dispatch
from python_peg import read_rules, required


class PythonActionTests(unittest.TestCase):
    def test_inventory(self):
        names = [r.name for r in required(read_rules(GRAMMAR / "python.gram"))]
        groups = claims(SPECS)
        selected = owners(groups, set(names))
        self.assertEqual(len(selected), 199)
        self.assertEqual(len(groups), 26)
        self.assertEqual(selected["file"], "Statement")
        self.assertEqual(selected["annotation"], "Forward")
        self.assertEqual(selected["tstring_full_format_spec"], "Format")
        self.assertEqual(selected["func_type_comment"], "Leaf")
        self.assertEqual(selected["break_stmt"], "Keyword")
        self.assertEqual(selected["augassign"], "Augmented")

    def test_generated_coverage(self):
        source = (SRC / "parser/dispatch.rt").read_text()
        names = [r.name for r in required(read_rules(GRAMMAR / "python.gram"))]
        cases = dispatch(source, set(names))
        rows = [cases[name] for name in names]
        text = render(source)
        self.assertEqual(text, (SPECS / "PythonActions.antt").read_text())
        self.assertEqual(re.findall(r"^owner (.*?) = from\w+$", text, re.M), rows)
        self.assertEqual(re.findall(r"^unique (.*?) = refl$", text, re.M), rows)
        self.assertEqual(re.findall(r"^routed (.*?) _ _ _ _ = refl$", text, re.M), rows)
        expected = list(claims(SPECS))
        self.assertEqual(re.findall(r"^    includeIf from(\w+) ", text, re.M), expected)
        self.assertEqual(re.findall(r"^apply from(\w+) ", text, re.M), expected)

    def test_missing_and_spurious(self):
        with self.assertRaisesRegex(ValueError, "differ.*file"):
            owners({}, {"file"})
        with self.assertRaisesRegex(ValueError, "differ.*other"):
            owners({"Statement": ("file", "other")}, {"file"})

    def test_duplicate(self):
        with self.assertRaisesRegex(ValueError, "duplicate action for file"):
            owners({"Statement": ("file",), "Other": ("file",)}, {"file"})
        with self.assertRaisesRegex(ValueError, "duplicate action for file"):
            owners({"Statement": ("file", "file")}, {"file"})

    def test_orphan_and_empty(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            (folder / "NewShapes.antt").touch()
            with self.assertRaisesRegex(ValueError, "unrecognized action family New"):
                claims(folder)
            (folder / "NewActions.antt").touch()
            with self.assertRaisesRegex(ValueError, "no checked rules"):
                claims(folder)
            (folder / "NewShapes.antt").unlink()
            with self.assertRaisesRegex(ValueError, "no shape checks"):
                claims(folder)
