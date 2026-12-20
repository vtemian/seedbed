import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class KeywordTables(unittest.TestCase):
    def test_native_lookup_uses_the_lean_table_in_order(self):
        lean = (ROOT / "lean/Spec/Lexical/Names.lean").read_text()
        antt = (ROOT / "rattle/specs/Keywords.antt").read_text()
        entries = lean.split("def keywords :", 1)[1].split(":=", 1)[1].split("def soft_keywords", 1)[0]
        native = antt.split("keywords = ", 1)[1].split("abbrev pub text", 1)[0]
        words = re.findall(r'\("([A-Za-z]+)", \.(Kw[A-Za-z]+)\)', entries)
        self.assertEqual(len(words), 35)
        self.assertEqual(len({word for word, _ in words}), len(words))
        expected = ", ".join(f'("{word}", .{kind})' for word, kind in words)
        table = ", ".join(f'(codes "{word}", {kind})' for word, kind in words)
        self.assertEqual(re.sub(r"\s+", "", entries), f"[{expected}]".replace(" ", ""))
        self.assertEqual(" ".join(native.split()), f"[ {table} ]")
