import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import compare_lean
import port_proofs
import port_reference as reference
from test_compare_lean import dump


class ReplayReference(unittest.TestCase):
    pinned = (
        "crates/seedbed_python/src/parser.rs",
        "lean/SeedbedPython/Funs.lean",
        "lean/Proofs/Parser/MemoRow.lean",
        "lean/Proofs/Tokenize.lean",
        "tools/port_grammar.py",
    )
    shared = (
        "crates/seedbed_python/grammar/python.gram",
        "lean/Spec/Grammar.lean",
        "lean/Proofs/CSS.lean",
        "lean/Proofs/PHP/File.lean",
        "lean/Proofs/Rust/File.lean",
        "lean/Proofs/TypeScript/File.lean",
        "rattle/python/src/lib.rt",
        "tools/port_proofs.py",
    )
    removed = "lean/Proofs/Parser/Old.lean"
    added = "crates/seedbed_python/src/packed.rs"

    def setUp(self):
        work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = work / "repo"
        self.dest = work / "standard"
        self.root.mkdir()
        reference.git(self.root, "init", "--quiet")
        paths = self.pinned + self.shared + (self.removed,)
        for name in paths:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("standard")
        reference.git(self.root, "add", "--", *paths)
        self.pin = reference.git(self.root, "write-tree").decode().strip()
        (self.root / self.removed).unlink()
        for name in self.pinned + self.shared + (self.added,):
            (self.root / name).write_text("current")
        reference.git(self.root, "add", "--", *paths, self.added)
        self.current = reference.git(self.root, "write-tree")
        reference.prepare(self.root, self.dest, self.pin)

    def test_only_the_standard_python_model_is_pinned(self):
        reference.validate(self.root, self.dest, self.pin)
        for name in self.pinned + (self.removed,):
            self.assertEqual((self.dest / name).read_text(), "standard", name)
        for name in self.shared:
            self.assertEqual((self.dest / name).read_text(), "current", name)
        self.assertFalse((self.dest / self.added).exists())
        self.assertEqual(reference.git(self.root, "write-tree"), self.current)
        for directory in (self.root, self.dest):
            self.assertEqual(reference.git(directory, "diff", "--name-only"), b"")

    def test_destination_must_be_fresh(self):
        with self.assertRaises(FileExistsError):
            reference.prepare(self.root, self.dest, self.pin)

    def check_stale(self, directory, name):
        (directory / name).write_text("changed")
        with self.assertRaises(ValueError):
            reference.validate(self.root, self.dest, self.pin)
        reference.git(directory, "add", "--", name)
        with self.assertRaises(ValueError):
            reference.validate(self.root, self.dest, self.pin)

    def test_changed_specification(self):
        self.check_stale(self.root, "lean/Spec/Grammar.lean")

    def test_changed_reference_proof(self):
        self.check_stale(self.dest, "lean/Proofs/Tokenize.lean")

    def test_untracked_rattle_input(self):
        (self.root / "rattle/python/src/new.rt").write_text("new")
        with self.assertRaises(ValueError):
            reference.validate(self.root, self.dest, self.pin)


class ProofExports(unittest.TestCase):
    def setUp(self):
        self.folder = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.expected = {compare_lean.TABLE: {"Proofs.Table"}}
        self.enterContext(patch.object(reference.compare_proofs, "inventory", return_value=self.expected))
        self.enterContext(patch.object(port_proofs, "proof_sources", return_value={"source": "digest"}))
        self.intern = {}

    def export(self, label, literal=256, signature="claim", proof="proof"):
        folder = self.folder / label
        folder.mkdir()
        (folder / "lean.dump").write_bytes(dump(compare_lean.RUST_BOUND, literal))
        for name in ("overrides.dump", "memo.dump", "roots.txt"):
            (folder / name).write_text("roots")
        result = folder / "result"
        for name in ("left-out.tsv", "out/fail.tsv", "tree/antt-project.json", "tree/src/Test.antt",
                     "statements/Test.txt"):
            (result / name).parent.mkdir(parents=True, exist_ok=True)
            (result / name).touch()
        draft = result / "out/draft"
        draft.mkdir()
        row = dict(kind="thm", lean=compare_lean.TABLE, sig=signature, term=proof, uses=[])
        (draft / "Proofs.Table.jsonl").write_text('{"module":"Proofs.Table"}\n' + json.dumps(row))
        manifest = dict(sources={"source": "digest"}, grammar=True, modules=[], theorems=[],
                        sha256=port_proofs.hashes(folder))
        for path in (folder, result):
            (path / "manifest.json").write_text(json.dumps(manifest))
        port_proofs.publish_result(result, None)
        return reference.read(self.folder, folder, result, self.intern, set(self.expected))

    def test_both_signatures_must_match(self):
        original = self.export("original")
        self.assertEqual(original, self.export("same", proof="other"))
        self.assertNotEqual(original, self.export("lean", literal=512))
        self.assertNotEqual(original, self.export("antt", signature="different"))
        with self.assertRaisesRegex(ValueError, "expected a proof"):
            self.export("missing", proof="")

    def test_stale_dump(self):
        self.export("stale")
        folder = self.folder / "stale"
        (folder / "roots.txt").write_text("different")
        with self.assertRaisesRegex(ValueError, "stale"):
            reference.read(self.folder, folder, folder / "result", self.intern, set(self.expected))
