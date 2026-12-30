import json
import os
import re
import subprocess
import tempfile
import unittest
from argparse import Namespace
from graphlib import CycleError
from pathlib import Path
from unittest.mock import patch

import check_grammar
import compare_witnesses
import native_model
import port_examples
import port_grammar
import port_proofs as port
import port_replay


class ProofImports(unittest.TestCase):
    def test_python_proof_inputs_exclude_other_languages(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            lean = root / "lean"
            for prefix in ("Spec", "Proofs"):
                for module in ("Rust", "TypeScript", "RustName", "Parser/Rust", "Rust/Input", "TypeScript/Text"):
                    path = lean / prefix / f"{module}.lean"
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(f"theorem {module.replace('/', '_')}_spec : True := by trivial\n")
                modules = dict(port_examples.python_modules(lean, prefix))
                self.assertCountEqual(modules, [f"{prefix}.RustName", f"{prefix}.Parser.Rust"])
            self.assertCountEqual(port.proof_sources(root), [
                f"lean/{prefix}/{module}.lean"
                for prefix in ("Spec", "Proofs") for module in ("RustName", "Parser/Rust")
            ])
            self.assertEqual(check_grammar.python_theorems(lean / "Proofs"), {"RustName_spec", "Parser_Rust_spec"})

    def test_build_dependencies_first(self):
        modules = {
            "Proofs.Result": "import Proofs.Left\nimport Proofs.Right",
            "Proofs.Right": "import Spec.Shared",
            "Proofs.Left": "import Spec.Shared",
            "Spec.Shared": "import Aeneas\nimport SeedbedPython.Types",
        }
        done = []
        port.build_modules(modules, done.append, 2)
        self.assertEqual(done[0], "Spec.Shared")
        self.assertCountEqual(done[1:3], ["Proofs.Left", "Proofs.Right"])
        self.assertEqual(done[3:], ["Proofs.Result"])

    def test_no_fallback_to_original_module(self):
        for line in ("import Spec.Missing", "  public import Aeneas Spec.Missing"):
            with self.assertRaisesRegex(ValueError, "Spec.Missing"):
                port.build_order({"Proofs.Done": line})

    def test_cycle(self):
        with self.assertRaises(CycleError):
            port.build_order({"Spec.A": "import Spec.B", "Spec.B": "import Spec.A"})

    def test_failed_proof_stops_dependents(self):
        modules = {"Proofs.Later": "import Proofs.Early", "Proofs.Early": ""}

        def fail(name):
            self.assertEqual(name, "Proofs.Early")
            raise RuntimeError("failed proof")

        with self.assertRaisesRegex(RuntimeError, "failed proof"):
            port.build_modules(modules, fail, 2)

    def test_grammar_closes_over_its_imports(self):
        modules, _ = port_grammar.grammar(port.LEAN)
        done = []
        port.build_modules(modules, done.append, 2)
        self.assertCountEqual(done, port_grammar.MODULES)

    def test_future_names_use_the_shared_matcher_in_both_grammars(self):
        modules, iso = port_grammar.grammar(port.LEAN)
        self.assertIn("Spec.FutureName", modules)
        self.assertIn("Spec.UnicodeName", modules)
        self.assertIn("unicodeName src", modules["Spec.Checks"])
        self.assertRegex(iso, r"open Spec\.Check \([^)]*\bfutureMatches\b")
        for text in (modules["Spec.Checks"], iso):
            self.assertIn("level == 0 && futureMatches src m false", text)


class CompletedProofs(unittest.TestCase):
    def setUp(self):
        work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.folder = work / "dump"
        self.result = work / "result"
        self.folder.mkdir()
        for name in ("lean.dump", "roots.txt", "overrides.dump", "memo.dump"):
            (self.folder / name).write_text("test\n")
        self.manifest = dict(grammar=True, modules=[], theorems=[], sources={"test": "test"},
                             sha256=port.hashes(self.folder))
        self.enterContext(patch.object(port, "check_sources"))
        self.enterContext(patch.object(port, "implementation_hashes", return_value={"model": "ok"}))

    def check(self, failure=None, implementation=False):
        if implementation:
            self.manifest["implementation"] = {"model": "ok"}
        (self.folder / "manifest.json").write_text(json.dumps(self.manifest))
        base = self.folder / "base"
        base.mkdir()
        args = Namespace(folder=self.folder, output=self.result, link=False, against=None)

        def run(command, **kwargs):
            self.assertTrue(kwargs["check"])
            if command[0] == "translator":
                (self.result / "out/fail.tsv").touch()
                (self.result / "out/draft").mkdir()
                (self.result / "out/draft/Proofs.jsonl").write_text("draft")
                return
            self.assertEqual(command[1].name, "check.py")
            (self.result / "tree/src").mkdir(parents=True)
            (self.result / "tree/src/Proofs.antt").write_text("checked")
            (self.result / "tree/antt-project.json").write_text("{}")
            (self.result / "left-out.tsv").touch()
            self.assertFalse((self.result / "complete.json").exists())
            if failure:
                raise failure
            (self.result / "statements").mkdir()
            (self.result / "statements/axioms.txt").write_text("checked")

        with patch.object(port, "translator_for", return_value=("translator", base)), \
                patch.object(port.port_chunks, "split"), patch.object(port, "check_draft"), \
                patch.object(port.subprocess, "run", side_effect=run):
            port.check(args, self.folder)

    def test_interrupted_reference_cannot_supply_witnesses(self):
        with self.assertRaises(KeyboardInterrupt):
            self.check(KeyboardInterrupt())
        with self.assertRaisesRegex(ValueError, "missing completed"):
            compare_witnesses.attach(self.result, self.folder)

    def test_failed_kernel_cannot_supply_native_model(self):
        with self.assertRaises(subprocess.CalledProcessError):
            self.check(subprocess.CalledProcessError(1, "check.py"), implementation=True)
        with self.assertRaisesRegex(ValueError, "missing completed"):
            native_model.validate(self.folder, self.result)

    def test_success_and_stale_artifacts(self):
        self.check(implementation=True)
        native_model.validate(self.folder, self.result)
        for name in ("manifest.json", "tree/src/Proofs.antt", "tree/antt-project.json",
                     "out/draft/Proofs.jsonl", "out/fail.tsv", "left-out.tsv", "statements/axioms.txt"):
            with self.subTest(name=name):
                path = self.result / name
                saved = path.read_bytes()
                path.write_text("changed")
                with self.assertRaises(ValueError):
                    native_model.validate(self.folder, self.result)
                path.write_bytes(saved)
        extra = self.result / "out/draft/Parity.jsonl"
        extra.write_text("witness")
        with self.assertRaisesRegex(ValueError, "artifacts changed"):
            port.checked_manifest(self.result)
        with self.assertRaisesRegex(ValueError, "comparison scope"):
            port.publish_result(self.result, None)
        port.publish_result(self.result, "reference")
        self.assertEqual(port.checked_manifest(self.result), self.manifest)
        extra.unlink()
        with self.assertRaisesRegex(ValueError, "artifacts changed"):
            port.checked_manifest(self.result)


class SpecializedProofs(unittest.TestCase):
    def test_python_scope_excludes_other_languages(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        lean = root / "lean"
        for prefix in ("Spec", "Proofs"):
            for language in ("CSS", "TypeScript"):
                folder = lean / prefix / language
                folder.mkdir(parents=True)
                folder.with_suffix(".lean").write_text("theorem parse_file_correct : True := by trivial")
                (folder / "Input.lean").write_text(
                    "theorem parse_file_spec : True := by trivial\nexample : True := by trivial\n"
                )
        (lean / "Proofs/CSSName.lean").write_text("theorem kept : True := by trivial")
        (lean / "Spec/Input.lean").write_text("namespace Spec\nexample : True := by trivial\nend Spec\n")
        with patch.object(port, "LEAN", lean):
            self.assertCountEqual(port.modules(), ["Proofs.CSSName", "Spec.Input"])
        self.assertEqual(port.port_examples.inventory(lean), {"Spec.Input": ["Spec.case_Input_1"]})
        self.assertEqual(port.check_grammar.python_theorems(lean / "Proofs"), {"kept"})
        self.assertCountEqual(port.proof_sources(root), ["lean/Proofs/CSSName.lean", "lean/Spec/Input.lean"])

    def test_require_the_exported_proof_sources(self):
        names = [
            "lean/Spec/Lexical/Names.lean", "lean/Proofs/Parser/Pass.lean",
            "lean/SeedbedPython/Funs.lean", "lean/lean-toolchain", "crates/seedbed_python/src/lib.rs",
            "rattle/python/reference/NativeText.lean", "rattle/python/reference/CheckedFile.lean.in",
        ]
        with tempfile.TemporaryDirectory() as work, patch.object(port, "ROOT", Path(work)):
            for name in names:
                path = Path(work) / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("before")
            sources = port.proof_sources(Path(work))
            self.assertCountEqual(sources, names)
            port.check_sources(sources)
            with self.assertRaisesRegex(SystemExit, "missing proof source"):
                port.check_sources(None)
            for name in names:
                path = Path(work) / name
                path.write_text("after")
                with self.assertRaisesRegex(SystemExit, name):
                    port.check_sources(sources)
                path.unlink()
                with self.assertRaisesRegex(SystemExit, name):
                    port.check_sources(sources)
                path.write_text("before")
            (Path(work) / "lean/Spec/New.lean").touch()
            with self.assertRaisesRegex(SystemExit, "New.lean"):
                port.check_sources(sources)

    def test_changed_implementation_rejected_before_translation(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            for name in ("lean.dump", "roots.txt", "overrides.dump", "memo.dump"):
                (folder / name).write_text("test\n")
            manifest = dict(grammar=True, modules=[], theorems=[], sha256=port.hashes(folder),
                            implementation={"model": "before"})
            (folder / "manifest.json").write_text(json.dumps(manifest))
            args = Namespace(folder=folder, link=False, against=None)
            with patch.object(port, "implementation_hashes", return_value={"model": "after"}):
                with self.assertRaisesRegex(SystemExit, "changed since extraction"):
                    port.check(args, folder)

    def test_isolated_implementation_build(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "reference/SeedbedPython").mkdir(parents=True)
            env = {"LEAN_PATH": os.pathsep.join(str(root / p) for p in ("reference", "mathlib"))}
            with patch.object(port.port_runtime, "extract") as extract, \
                    patch.object(port.subprocess, "run") as run:
                port.compile_implementation(root, ["lean"], env)
            extract.assert_called_once_with(root / "implementation")
            self.assertEqual(env["LEAN_PATH"].split(os.pathsep),
                             [str(root / "implementation"), str(root / "mathlib")])
            self.assertEqual([call.args[0][-1].name for call in run.call_args_list],
                             ["Types.lean", "Funs.lean"])
            for call in run.call_args_list:
                self.assertEqual(call.kwargs["cwd"], root / "implementation")
                self.assertIs(call.kwargs["env"], env)
                self.assertTrue(call.kwargs["check"])

    def test_replay_preserves_theorems_and_specifications(self):
        baseline = port.all_sources(port_grammar.grammar(port.LEAN)[0])
        replay = port_replay.sources(baseline)
        port.build_modules(replay, lambda name: None, 2)
        self.assertEqual(set(replay) - set(baseline), {"Runtime", "Proofs.Parser.KeywordStep"})
        theorem = re.compile(r"\btheorem\s+(\S+)")
        for module, text in baseline.items():
            result = replay[module]
            self.assertNotIn("import SeedbedPython.Funs", result)
            self.assertFalse(set(theorem.findall(text)) - set(theorem.findall(result)), module)
            if module.startswith("Spec."):
                self.assertEqual(result.replace("import Runtime", "import SeedbedPython.Funs"), text)
        for kind in ("pass", "break", "continue"):
            self.assertIn(f"theorem runtime_{kind} : statement.parse_{kind}_stmt =",
                          replay["Proofs.Parser.KeywordStep"])
        self.assertIn("theorem int_digits_skip", replay["Proofs.CheckInt"])

    def scope(self, **changes):
        args = Namespace(
            module=[], theorem=[], implementation=False, lexical=False, grammar=False, native=False,
            specialize=False, examples=False,
        )
        vars(args).update(changes)
        options = port.select_scope(args)
        return args, options

    def test_default_includes_all_proofs(self):
        args, options = self.scope()
        self.assertTrue(args.specialize)
        self.assertIn("Proofs.CheckedFileTokenize", options)
        self.assertIn("Spec.Examples", options)
        selected, _ = port_grammar.grammar(port.LEAN)
        sources = port.all_sources(selected)
        self.assertCountEqual(sources, port.modules())
        port.build_modules(sources, lambda name: None, 2)

    def test_implementation_also_exports_the_reusable_buffers(self):
        _, reference = self.scope()
        args, implementation = self.scope(implementation=True)
        self.assertTrue(args.specialize)
        self.assertEqual(args.theorem, [])
        buffers = "seedbed_python.parser.ParseBuffers"
        self.assertNotIn(buffers, reference)
        self.assertEqual(implementation, [*reference, "-r", buffers])

    def test_subset_and_named_exports(self):
        args, _ = self.scope(examples=True)
        self.assertTrue(args.specialize)
        self.assertIn("Spec.Lexical.TokenExamples", args.module)
        args, _ = self.scope(grammar=True)
        self.assertEqual(args.module, port_grammar.MODULES)
        self.assertFalse(args.specialize)
        args, options = self.scope(module=["Proofs.Parser.Assembly"], specialize=True)
        self.assertTrue(args.specialize)
        self.assertEqual(options, ["-m", "Proofs.Parser.Assembly"])
        self.assertFalse(self.scope(native=True)[0].specialize)

    def test_native_prefixes(self):
        names = "NativeAscii NativeLines NativeBlanks NativeUtf8 NativeText NativeBlock NativeEntry".split()
        args, _ = self.scope(native=True)
        self.assertEqual(args.module, names)
        for end in range(1, len(names) + 1):
            prefix = names[:end]
            _, options = self.scope(module=prefix)
            self.assertEqual(options, [s for module in prefix for s in ("-m", module, "-k", module)])
        with self.assertRaises(SystemExit):
            self.scope(module=names[::-1])

    def test_missing_rule_and_dispatch_shadow(self):
        roots = {"seedbed_python.parser.dispatch.Rule.parse_total"}
        with self.assertRaises(SystemExit) as error:
            port.check_coverage(roots)
        message = str(error.exception)
        self.assertIn("seedbed_python.parser.parse_pass_stmt_spec", message)
        self.assertIn("seedbed_python.checkpass.tokenize_then_parse_checked_correct", message)
        self.assertIn("parse_total", message)

    def test_require_the_exact_theorem_owner(self):
        required = port.required_proofs()
        port.check_coverage(required)
        name = "seedbed_python.checkpass.text_is_eq"
        with self.assertRaisesRegex(SystemExit, name):
            port.check_coverage(required - {name} | {"Spec.text_is_eq"})

    def test_reject_incomplete_or_duplicate_inventory(self):
        inventory = port.check_grammar.listed(port.check_grammar.GRAMMAR / "theorems.txt")
        for entries in ([], inventory[1:], inventory + inventory[:1]):
            with patch.object(port.check_grammar, "listed", return_value=entries):
                with self.assertRaisesRegex(SystemExit, "theorems.txt"):
                    port.required_proofs()

    def test_theorem_selection_requires_a_proof(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "Spec.Test.jsonl"
            for kind, term in (("def", "body"), ("thm", ""), ("thm", "proof")):
                row = dict(lean="Spec.p", kind=kind, term=term)
                path.write_text('{"module":"Spec.Test"}\n' + json.dumps(row) + "\n")
                if kind == "thm" and term:
                    port.check_draft(path.parent, ["Spec.p"], [])
                else:
                    with self.assertRaisesRegex(SystemExit, "Spec.p"):
                        port.check_draft(path.parent, ["Spec.p"], [])

    def test_transport_requires_all_three_lemmas(self):
        with tempfile.TemporaryDirectory() as work:
            with self.assertRaisesRegex(SystemExit, "checkpass.same_text_eq"):
                port.check_draft(Path(work), [], ["TextEq", "Transport"])


if __name__ == "__main__":
    unittest.main()
