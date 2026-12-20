import tempfile
import unittest
from pathlib import Path

import native_deps
import port_chunks


def declaration(name, *refs):
    return dict(name=name, kind="def", sig=f"pub {name} : Bool", body=f"{name} = true", uses=[], term_uses=refs)


class ProofDependencies(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.out = self.root / "library"
        (self.root / "out/draft").mkdir(parents=True)
        self.module("SeedbedPython.Types", declaration("TypeName"))
        self.module("Spec.Lex", declaration("Unused"), declaration("Keep", ["TypeName", "ml.SeedbedPython.Types"]))
        self.roots = [("Proofs.Parser.Check", "proof")]
        self.file = self.module("Proofs.Parser.Check", declaration("proof", ["local", "ml.Spec.Lex", "Keep"]))

    def module(self, name, *rows):
        draft = self.root / f"out/draft/{name}.jsonl"
        draft.write_bytes(b"".join(map(port_chunks.encode, ({"module": name}, *rows))))
        file = native_deps.path(self.root / "tree/src", name)
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(native_deps.render(name, rows, []))
        return file

    def test_selects_transitive_declarations_with_import_aliases(self):
        names = native_deps.collect(self.root, self.out, self.roots, [])
        self.assertEqual(names, ["Proofs", "SeedbedPython", "Spec"])
        self.assertIn("pub mod Parser", (self.out / "Proofs.antt").read_text())
        self.assertIn("from ml.Spec.Lex use Keep as local", (self.out / "Proofs/Parser/Check.antt").read_text())
        self.assertNotIn("Unused", (self.out / "Spec/Lex.antt").read_text())
        self.assertIn("pub TypeName", (self.out / "SeedbedPython/Types.antt").read_text())

    def test_refuses_stale_or_incomplete_declarations(self):
        with self.assertRaisesRegex(ValueError, "missing declaration"):
            native_deps.collect(self.root, self.out, [("Spec.Lex", "Missing")], [])
        self.file.write_text(self.file.read_text().replace("true", "false"))
        with self.assertRaisesRegex(ValueError, "differ from draft"):
            native_deps.collect(self.root, self.out, self.roots, [])
