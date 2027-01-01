import re
import tempfile
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path
from unittest.mock import patch

from grammar import TARGET, render as render_grammar
from inventory import OUT, PRODUCTIONS, SNAPSHOTS, SYMBOLS, main, pinned, render
from reference import check_reference, equations


def rows(filename, header):
    first, *records = (OUT / filename).read_text().splitlines()
    if first != header:
        raise ValueError(f"unexpected columns in {filename}")
    return [dict(zip(header.split("\t"), line.split("\t"), strict=True)) for line in records]


class InventoryTests(unittest.TestCase):
    def test_lean_grammar(self):
        self.assertEqual(TARGET.read_bytes(), render_grammar().encode())

    def test_reference_equations(self):
        xml = ET.fromstring("""
            <report>
              <grammar>
                <terminals>
                  <terminal name="+" symbol-number="12" token-number="43" prec="24" assoc="left"/>
                  <terminal name="integer" symbol-number="21" token-number="260"/>
                </terminals>
                <nonterminals><nonterminal name="expr" symbol-number="331"/></nonterminals>
                <rules>
                  <rule number="1"><lhs>expr</lhs><rhs><empty/></rhs></rule>
                  <rule number="2" percent_prec="+"><lhs>expr</lhs>
                    <rhs><symbol>+</symbol><symbol>integer</symbol></rhs></rule>
                </rules>
              </grammar>
              <automaton><state><solved-conflicts>
                <resolution rule="2" symbol="+" type="reduce"/>
                <resolution rule="1" symbol="+" type="shift"/>
                <resolution rule="2" symbol="integer" type="error"/>
              </solved-conflicts></state></automaton>
            </report>
        """)
        cases = equations(xml)
        self.assertEqual(cases[:5], [
            "rule 1 = some ⟨331, [], none⟩",
            "rule 2 = some ⟨331, [12, 21], some 12⟩",
            "priority 2 = none", "priority 12 = some ⟨24, .left⟩", "priority 21 = none",
        ])
        self.assertEqual(len(cases[5:-3]), 413)
        for token, expected in [(43, "some 12"), (38, "none"), (257, "some 2"), (260, "some 21")]:
            self.assertEqual(cases[5 + token], f"terminal {token} = {expected}")
        self.assertEqual(cases[-3:], [
            "conflict 2 12 = .reduce", "conflict 1 12 = .shift", "conflict 2 21 = .reject",
        ])
        with self.assertRaisesRegex(ValueError, "unexpected PHP conflict"):
            check_reference(xml, TARGET.parent)
        xml.find("grammar/terminals/terminal").set("assoc", "other")
        with self.assertRaisesRegex(ValueError, "unknown associativity"):
            equations(xml)

    def test_pins_reject_drift(self):
        for name, expected in SNAPSHOTS.items():
            pinned(OUT / name, expected)
        with tempfile.TemporaryDirectory() as folder:
            for name, old, new in [
                ("symbols.tsv", b'"integer"', b'"int"'),
                ("productions.tsv", b"0\t1\t304", b"0\t0\t304"),
                ("productions.tsv", b"start END", b"END start"),
                ("productions.tsv", b"\tT_NOELSE\n", b"\t-\n"),
                ("productions.tsv", b"%empty", b"expr"),
                ("NOTICE", b"Zend", b""),
            ]:
                path = Path(folder) / name
                path.write_bytes((OUT / name).read_bytes().replace(old, new, 1))
                with self.subTest(old=old), self.assertRaises(ValueError):
                    pinned(path, SNAPSHOTS[name])

    def test_external_tokens_and_aliases(self):
        table = rows("symbols.tsv", SYMBOLS)
        self.assertEqual([int(x["id"]) for x in table], list(range(374)))
        self.assertEqual(len({x["display"] for x in table}), 374)
        tokens = {x["name"]: x for x in table if x["token"] != "-"}
        self.assertEqual(len(tokens), 185)
        self.assertEqual(tokens["ZENDUNDEF"]["id"], "2")
        self.assertEqual(tokens["T_LNUMBER"]["token"], "260")
        self.assertEqual(tokens["T_ENCAPSED_AND_WHITESPACE"]["display"], '"string content"')
        self.assertEqual(tokens["T_PIPE"]["display"], '"\'|>\'"')
        self.assertEqual(tokens["T_POW"]["associativity"], "right")
        self.assertEqual(tokens["T_IS_EQUAL"]["associativity"], "nonassoc")
        self.assertLess(int(tokens["'+'"]["precedence"]), int(tokens["'*'"]["precedence"]))

    def test_every_production(self):
        symbols = rows("symbols.tsv", SYMBOLS)
        rules = rows("productions.tsv", PRODUCTIONS)
        names = {x["name"] for x in symbols}
        nonterminals = {x["name"] for x in symbols if x["token"] == "-"}
        self.assertEqual(len(names), 374)
        self.assertEqual(len(nonterminals), 189)
        self.assertEqual({x["lhs"] for x in rules}, nonterminals)
        self.assertEqual([int(x["rule"]) for x in rules], list(range(635)))
        self.assertEqual([int(x["table"]) for x in rules], list(range(1, 636)))
        self.assertEqual((rules[0]["lhs"], rules[0]["rhs"]), ("$accept", "start END"))
        self.assertEqual(rules[448]["rhs"], "expr '+' expr")
        self.assertEqual(rules[450]["rhs"], "expr '*' expr")
        for rule in rules:
            if rule["rhs"] != "%empty":
                self.assertTrue(rule["rhs"] and set(rule["rhs"].split(" ")) <= names, rule)
        empty = [x["lhs"] for x in rules if x["rhs"] == "%empty"]
        self.assertEqual(len(empty), 49)
        midrules = [x for x in empty if re.fullmatch(r"\$?@\d+", x)]
        self.assertEqual(midrules, ["$@1", "$@2", "$@3"] + [f"@{i}" for i in range(4, 12)])
        overrides = {i: x["percent_prec"] for i, x in enumerate(rules) if x["percent_prec"] != "-"}
        self.assertEqual(overrides, {255: "T_NOELSE", 456: "'~'", 457: "'~'", 505: "PREC_ARROW_FUNCTION"})

    def test_unpinned_grammar_stops_before_generation(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder)
            (source / "Zend").mkdir()
            (source / "Zend/zend_language_parser.y").write_text("different input")
            with self.assertRaisesRegex(ValueError, "differs from PHP"):
                render(source)

    def test_unexpected_report_leaves_snapshots_untouched(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)
            (path / "Zend").mkdir()
            (path / "Zend/zend_language_parser.y").touch()
            saved = path / "symbols.tsv"
            saved.write_bytes(b"existing")
            with patch("sys.argv", ["inventory.py", "--write", folder]), patch("inventory.OUT", path), \
                    patch("inventory.render", return_value=({"symbols.tsv": b"changed"}, None)):
                with self.assertRaisesRegex(ValueError, "unexpected PHP inventory"):
                    main()
            self.assertEqual(saved.read_bytes(), b"existing")
