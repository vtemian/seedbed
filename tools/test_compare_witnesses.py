import tempfile
import unittest
from pathlib import Path

import compare_lean as lean
import compare_witnesses as witnesses
import port_chunks as chunks


def module(draft, name, *rows):
    with (draft / f"{name}.jsonl").open("xb") as file:
        file.write(chunks.encode({"module": name}))
        for row in rows:
            file.write(chunks.encode(row))


class ProofWitnesses(unittest.TestCase):
    def setUp(self):
        self.module = "ml.SeedbedPython.FunsPart003"
        self.source = {("old-helper", self.module): "seedbed_python.lexer.cursor.is_digit"}
        self.target = {"seedbed_python.lexer.ascii.is_digit": ("is_digit", chunks.HOME)}
        self.proof = ["renamed", "ml.Proofs.Lexer"]
        self.row = dict(name="original", lean="lexer.spec", sig="abbrev pub original : old-helper x",
                        uses=[["old-helper", self.module]], kind="thm", term="original = reference")

    def witness(self, row):
        return witnesses.witness(1, row, self.proof, self.source, self.target)

    def test_substitute_only_the_exact_function(self):
        result = self.witness(dict(self.row, sig="pub original : old-helper old-helper-long"))
        self.assertEqual(result["sig"], "pub parity-1 : is_digit old-helper-long")
        self.assertEqual(result["uses"], [["is_digit", chunks.HOME]])
        for ty in ["old-helper-long", "(is_digit : A) → old-helper is_digit", ""]:
            with self.assertRaises(ValueError):
                self.witness(dict(self.row, sig="pub original : " + ty))

    def test_bound_proof_only_in_its_table(self):
        self.source["old-helper", self.module] = lean.RUST_BOUND
        self.target[lean.RATTLE_BOUND] = ("bound", chunks.HOME)
        with self.assertRaises(KeyError):
            self.witness(self.row)
        self.assertEqual(self.witness(dict(self.row, lean=lean.TABLE))["sig"], "pub parity-1 : bound x")

    def test_continuation_table_uses_the_usize_bound_after_proof_sharing(self):
        self.source["old-helper", self.module] = "seedbed_python.parser.action.widen._proof_1"
        self.target["seedbed_python.lexer.name.CONTINUATION_CLASS._proof_1"] = ("two-u8", chunks.HOME)
        self.target["seedbed_python.check.no_alias_loop._proof_1"] = ("loop", self.module)
        self.target["seedbed_python.check.unicode_move._proof_3"] = ("width-usize", self.module)
        result = self.witness(dict(self.row, lean="seedbed_python.lexer.name.continuation_table"))
        self.assertEqual(result["sig"], "pub parity-1 : width-usize x")
        self.assertEqual(result["uses"], [["width-usize", self.module]])

    def test_apply_the_implementation_proof_to_the_reference_statement(self):
        with tempfile.TemporaryDirectory() as work:
            left, right = Path(work) / "rust", Path(work) / "rattle"
            for path in (left, right):
                path.mkdir()
            module(left, self.module[3:], dict(name="old-helper", lean=next(iter(self.source.values()))))
            module(right, chunks.MODULE, dict(name="is_digit", lean=next(iter(self.target))))
            module(left, "Proofs.Lexer", self.row)
            module(right, "Proofs.Lexer", dict(self.row, name="renamed", sig="pub renamed : True",
                                               term="renamed = my-proof"))
            witnesses.write(left, right, {"lexer.spec": {"Proofs.Lexer"}})
            row, = chunks.rows(right / "Parity.jsonl")
            self.assertEqual(row["sig"], "pub parity-1 : is_digit x")
            self.assertEqual(row["term"], "parity-1 = renamed")
            self.assertEqual(row["term_uses"], [self.proof])
            with self.assertRaises(SystemExit):
                witnesses.write(left, right, {"missing": {"Proofs.Lexer"}})
