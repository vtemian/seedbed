import tempfile
import unittest
from pathlib import Path

import port_chunks as chunks


def declaration(name, *deps):
    return {
        "name": name,
        "lean": "Spec." + name,
        "kind": "def",
        "sig": f"abbrev pub {name} : ℕ",
        "body": f"{name} = 0",
        "uses": [[dep, chunks.HOME] for dep in deps],
        "term_uses": [],
    }


class Partition(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.draft = Path(work.name) / "draft"
        self.draft.mkdir()

    def put(self, module, *rows):
        path = self.draft / f"{module}.jsonl"
        path.write_bytes(chunks.encode({"module": module}) + b"".join(map(chunks.encode, rows)))
        return path

    def test_move_only_references(self):
        first = declaration("a")
        second = declaration("b", "a")
        proof = declaration("p", "b")
        proof.update(kind="thm", body="", term="p = foo a", term_uses=[["a", chunks.HOME]])
        self.put(chunks.MODULE, first, second)
        self.put("Proofs", proof)
        untouched = self.put("Other", declaration("u"))
        original = untouched.read_bytes()
        chunks.split(self.draft, 1)
        self.assertEqual(original, untouched.read_bytes())
        first_file = self.draft / "SeedbedPython.FunsPart001.jsonl"
        second_file = self.draft / "SeedbedPython.FunsPart002.jsonl"
        second["uses"] = [["a", "ml." + first_file.stem]]
        proof["uses"] = [["b", "ml." + second_file.stem]]
        proof["term_uses"] = second["uses"]
        self.assertEqual(list(chunks.rows(first_file)), [first])
        self.assertEqual(list(chunks.rows(second_file)), [second])
        self.assertEqual(list(chunks.rows(self.draft / "Proofs.jsonl")), [proof])
        self.assertEqual(list(chunks.theorem_names(self.draft)), ["Spec.p"])

    def test_no_split_on_small_module(self):
        path = self.put(chunks.MODULE, declaration("a"), declaration("b"))
        chunks.split(self.draft)
        self.assertEqual(list(self.draft.iterdir()), [path])

    def test_reject_unsafe_boundaries(self):
        a = declaration("a")
        for rows in (
            (a, a),
            (declaration("b", "missing"),),
            (declaration("b", "a"), a),
            ({**a, "sig": "def a : ℕ"},),
            ({**a, "body": ""},),
        ):
            path = self.put(chunks.MODULE, *rows)
            with self.assertRaises(ValueError):
                chunks.split(self.draft, 1)
            self.assertTrue(path.exists())


if __name__ == "__main__":
    unittest.main()
