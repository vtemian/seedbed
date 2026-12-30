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

    def test_function_parts_index_includes_secondary_names_and_rejects_duplicates(self):
        first = "SeedbedPython.FunsPart022"
        second = "SeedbedPython.FunsPart023"
        with self.assertRaisesRegex(ValueError, "missing checked function"):
            native_deps.parts(self.root)
        self.module(first, dict(declaration("loop"), names=["loop-eq_def"]))
        self.module(second, declaration("finish"))
        self.assertEqual(native_deps.parts(self.root), {"loop": first, "loop-eq_def": first, "finish": second})
        self.module(second, declaration("loop-eq_def"))
        with self.assertRaisesRegex(ValueError, "ambiguous declaration loop-eq_def"):
            native_deps.parts(self.root)

    def test_resolves_multiline_imports_by_original_name_and_keeps_aliases(self):
        self.module("SeedbedPython.FunsPart022", declaration("loop"))
        self.module("SeedbedPython.FunsPart023", declaration("loop-eq_def"), declaration("finish"))
        parts = native_deps.parts(self.root)
        unchanged = """from ml.Spec.Lex use unused
from ml.SeedbedPython.FunsPart023 use finish,
    loop-eq_def as proof
"""
        self.assertEqual(native_deps.resolve(unchanged, parts), unchanged)
        text = """from ml.SeedbedPython.FunsPart022 use loop, loop-eq_def as proof,
    finish as done

result = proof loop done
"""
        expected = """from ml.SeedbedPython.FunsPart022 use loop
from ml.SeedbedPython.FunsPart023 use loop-eq_def as proof, finish as done

result = proof loop done
"""
        self.assertEqual(native_deps.resolve(text, parts), expected)
        self.assertEqual(native_deps.resolve(expected, parts), expected)

    def test_split_namespace_keeps_unmoved_members_and_avoids_name_collisions(self):
        parts = {"read": "SeedbedPython.FunsPart022", "read-more": "SeedbedPython.FunsPart023"}
        text = """use ml.SeedbedPython.FunsPart022 as impl
use ml.Other as impl_FunsPart023

description = "impl.missing"
call = impl.read (impl.read-more impl.read-more.0) other.impl.read-more new-impl.read-more
"""
        expected = """use ml.SeedbedPython.FunsPart022 as impl
use ml.SeedbedPython.FunsPart023 as impl_FunsPart023_
use ml.Other as impl_FunsPart023

description = "impl.missing"
call = impl.read (impl_FunsPart023_.read-more impl_FunsPart023_.read-more.0) other.impl.read-more new-impl.read-more
"""
        self.assertEqual(native_deps.resolve(text, parts), expected)
        self.assertEqual(native_deps.resolve(expected, parts), expected)

    def test_moving_a_whole_namespace_and_reusing_an_existing_binding(self):
        parts = {"a": "SeedbedPython.FunsPart024", "b": "SeedbedPython.FunsPart023"}
        text = """use ml.SeedbedPython.FunsPart022 as early
use ml.SeedbedPython.FunsPart023 as late
check = early.a early.b late.b
"""
        expected = """use ml.SeedbedPython.FunsPart024 as early
use ml.SeedbedPython.FunsPart023 as late
check = early.a late.b late.b
"""
        self.assertEqual(native_deps.resolve(text, parts), expected)

    def test_resolves_both_specifications_and_generated_proof_bodies(self):
        spec = self.root / "specs/Nodes.antt"
        proof = self.root / "proofs/Lib.antt"
        spec.parent.mkdir()
        proof.parent.mkdir()
        spec.write_text("from ml.SeedbedPython.FunsPart022 use from_nodes\n")
        proof.write_text("use ml.SeedbedPython.FunsPart022 as early\nf = early.from_nodes x\n")
        native_deps.resolve_package(self.root, {"from_nodes": "SeedbedPython.FunsPart023"})
        self.assertEqual(spec.read_text(), "from ml.SeedbedPython.FunsPart023 use from_nodes\n")
        self.assertEqual(proof.read_text(), "use ml.SeedbedPython.FunsPart023 as early\nf = early.from_nodes x\n")

    def test_resolver_rejects_missing_names_and_ambiguous_namespaces(self):
        for text in ("from ml.SeedbedPython.FunsPart022 use missing as alias",
                     "use ml.SeedbedPython.FunsPart022 as impl\nx = impl.missing"):
            with self.assertRaisesRegex(ValueError, "missing declaration missing"):
                native_deps.resolve(text, {})
        with self.assertRaisesRegex(ValueError, "ambiguous namespace impl"):
            native_deps.resolve("use ml.SeedbedPython.FunsPart022 as impl\nuse ml.SeedbedPython.FunsPart023 as impl", {})
