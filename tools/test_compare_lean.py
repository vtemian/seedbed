import json
import struct
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import compare_lean as lean


def dump(bound, literal=256, theorem="Proofs.Table", kind=lean.THEOREM):
    labels = ["", "SeedbedPython.Funs", theorem, bound, lean.TABLE]
    names = bytearray()
    ends = []
    for label in labels:
        names.extend(label.encode())
        ends.append(len(names))
    expressions = [1, 2, lean.NAT << 28 | 1, literal,
                   2, 3, lean.LIST << 28, 0, lean.CONST << 28 | 3, 1]
    declarations = [2, 1, 0, 2, 0,
                    3, 0, 0, 4, 0, kind, 4,
                    4, 1, 0, 6, 0, lean.THEOREM, 6, 0]
    first = 4 + len(expressions) // 2
    last = first + len(declarations) // 2
    words = expressions + declarations + [len(labels), *ends]
    return (struct.pack("<8sQQQ", b"LNDUMP1", first, last, last)
            + struct.pack(f"<{len(words)}I", *words) + names)


class CompareLean(unittest.TestCase):
    def setUp(self):
        self.expected = {lean.TABLE: {"Proofs.Table"}}
        self.intern = {}

    def test_reject_stale_model_even_when_the_dump_matches(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            for name in ("lean.dump", "overrides.dump", "roots.txt", "memo.dump"):
                (folder / name).write_text("unchanged")
            manifest = dict(sources={"tools/example.py": "before"}, sha256=lean.port_proofs.hashes(folder),
                            implementation={"model": "before"})
            (folder / "manifest.json").write_text(json.dumps(manifest))
            with patch.object(lean.port_proofs, "check_sources"), \
                    patch.object(lean.port_proofs, "implementation_hashes", return_value={"model": "after"}):
                with self.assertRaisesRegex(ValueError, "changed Rattle implementation"):
                    lean.read(folder, self.expected, False, self.intern)

    def test_require_the_type_of_the_generated_proof(self):
        left = lean.signatures(dump(lean.RUST_BOUND), self.expected, True, self.intern)
        right = lean.signatures(dump(lean.RATTLE_BOUND), self.expected, False, self.intern)
        self.assertEqual(left, right)
        other = lean.signatures(dump(lean.RATTLE_BOUND, 255), self.expected, False, self.intern)
        self.assertNotEqual(left, other)
        self.assertEqual(left[lean.TABLE], other[lean.TABLE])
        for data in (dump(lean.RUST_BOUND, kind=lean.OPAQUE), dump(lean.RUST_BOUND, theorem="Proofs.Other"),
                     dump(lean.RUST_BOUND)[:-5]):
            with self.assertRaises(ValueError):
                lean.signatures(data, self.expected, True, self.intern)

    def test_compare_by_name_and_binding_structure(self):
        def claim(label, binder, variable, aliases):
            words = [4, 6, lean.LIST << 28, 0, lean.CONST << 28 | 1, 1,
                     lean.VAR << 28 | variable, 0, lean.PI << 28 | 2, 3, binder, 0]
            return lean.term(words, ["", label, "a", "b"], aliases, self.intern)

        old = "seedbed_python.check.is_quote"
        shared = "seedbed_python.lexer.string.is_quote"
        value = claim(old, 2, 0, lean.ALIASES)
        self.assertEqual(value, claim(shared, 3, 0, {}))
        self.assertNotEqual(value, claim(shared, 2, 1, {}))
        self.assertNotEqual(value, claim(old, 2, 0, {}))
        self.assertNotEqual(value, claim("other.is_quote", 2, 0, lean.ALIASES))

    def test_reject_short_expression(self):
        with self.assertRaises(ValueError):
            lean.term([1, 2, lean.STR << 28 | 8, 0], [], {}, self.intern)
