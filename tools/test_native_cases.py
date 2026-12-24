import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import native_cases
import native_model
import port_runtime

LEAN = """def tree.NodeId := Std.U32

inductive parser.Input where
| A : parser.Input
| B : parser.Input
| C : parser.Input

inductive tree.Output where
| X : tree.Output
| Y : tree.Output
"""

SOURCE = """#![dialect(Rust)]

use crate::tree::Output;

#[inline]
#[total]
fn operator(op: Input) -> Option<Output> {
    match op {
        Input::A
        | Input::B => Some(Output::X),
        Input::C => None,
    }
}
"""


def data(name, labels):
    ty = name.split(".")[-1]
    sig = f"pub data {ty} where\n" + "".join(f"  {ty}-{label}-con : {ty}\n" for label in labels)
    return dict(lean="seedbed_python." + name, name=ty, kind="data", sig=sig)


class CaseLinks(unittest.TestCase):
    def test_links_the_named_operation_without_changing_the_program(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            for name in ("src", "proofs", "specs"):
                (root / name).mkdir()
            source = root / "src/parser.rt"
            source.write_text(SOURCE)
            lib = root / "proofs/Lib.antt"
            lib.write_text("from Rattle.seedbed_python.crate.needs use\n    other-goal\n")
            definitions = [dict(lean="seedbed_python.parser.operator", kind="def", name="impl-operator")]
            types = [data("parser.Input", "ABC"), data("tree.Output", "XY")]
            with patch.object(native_cases, "FUNCTIONS", {"parser": ("operator",)}):
                native_cases.attach(root, LEAN, types, definitions)
            linked = source.read_text()
            self.assertIn("ensures { cases.Model-operator op result }", linked)
            self.assertIn("#[inline]\n#[total]\nfn operator", linked)
            (root / "parser.rs").write_text(port_runtime.erase("parser", SOURCE))
            native_model.check_program(root, root / "src")
            source.write_text(linked.replace("Output::X", "Output::Y"))
            with self.assertRaisesRegex(ValueError, "executable source"):
                native_model.check_program(root, root / "src")
            self.assertIn("parser-operator-returns-goal", lib.read_text())
            cases = (root / "specs/Cases.antt").read_text()
            self.assertIn("(impl.impl-operator m)", cases)
            self.assertEqual(cases.count("Option-some-con model.Output-X-con, refl, refl"), 2)
            self.assertIn("model.Input-C-con = (Option-none-con, refl, refl)", cases)

    def test_inverts_each_token_constructor_and_checks_its_numeric_tag(self):
        lean = """def tree.NodeId := Std.U32

inductive token.TokenKind where
| A : token.TokenKind
| B : token.TokenKind
"""
        record = data("token.TokenKind", "AB")
        disc = {"name": "TokenKind-read_discriminant", "kind": "def", "body": """
           TokenKind-A-con ↦ Isize-of_int (ℤ.of_nat 0) Foo-proof_1 |
           TokenKind-B-con ↦ Isize-of_int
             (ℤ.of_nat 1) TokenKind-read_discriminant-proof_2 ]"""}
        text = native_cases.token_kinds(lean, [record, disc])
        self.assertIn("unproject rt.token-TokenKind.B = model.TokenKind-B-con", text)
        self.assertIn("undo model.TokenKind-A-con = refl", text)
        self.assertIn("(ℤ.of_nat 1) model.TokenKind-read_discriminant-proof_2", text)
        for tag in ("0", "7", "?"):
            disc2 = dict(disc, body=disc["body"].replace("of_nat 1", f"of_nat {tag}"))
            with self.subTest(tag=tag), self.assertRaisesRegex(ValueError, "discriminants"):
                native_cases.token_kinds(lean, [record, disc2])

    def test_rejects_missing_repeated_or_unknown_variants(self):
        for body in [
            "I::A => O::X,",
            "I::A | I::B | I::A => O::X,",
            "I::A | I::B | I::C => O::X,",
            "I::A | I::B => O::Y,",
            "I::A | I::B => None,",
        ]:
            with self.subTest(body=body), self.assertRaises(ValueError):
                native_cases.mapping(body, "I", {"A", "B"}, "O", {"X"}, False)
