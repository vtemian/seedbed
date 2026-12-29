import json
import shutil
import tempfile
import unittest
from pathlib import Path

import link_rattle as link
import port_proofs as port
import port_runtime


class NativeLexer(unittest.TestCase):
    def test_large_proof_build_only_changes_the_parser_library(self):
        with tempfile.TemporaryDirectory() as work:
            target = Path(work)
            build = target / "BUILD.bazel"
            link.build_file(target)
            ordinary = build.read_text()
            link.build_file(target, large=True)
            full = build.read_text()
        setting = "    large = True,\n"
        self.assertIn('    name = "seedbed_python",\n' + setting, full)
        self.assertEqual(full.replace(setting, "", 1), ordinary)

    def test_only_ghost_changes(self):
        self.check_module("NativeAscii", "ascii", link.ASCII, 5)
        self.check_module("NativeLines", "cursor", link.LINES, 4)

    def check_module(self, module, file, rows, expected):
        with tempfile.TemporaryDirectory() as work:
            target = Path(work)
            for directory in ("src", "specs", "proofs"):
                shutil.copytree(link.RATTLE / directory, target / directory)
            link.connect(target, module, file, rows)
            path = Path(f"src/lexer/{file}.rt")
            generated = (target / path).read_text().splitlines(keepends=True)
            plain = "".join(
                line for line in generated
                if "ensures model" not in line and f"{module} as reference" not in line
            )
            self.assertEqual(plain.replace("ensures value", "ensures"), (link.RATTLE / path).read_text())
            self.assertEqual(sum("ensures model" in line for line in generated), expected)

    def test_missing_duplicate_or_partial_function(self):
        src = (link.RATTLE / "src/lexer/ascii.rt").read_text()
        for bad in ("", src + src, src.replace("#[total]", "")):
            with self.assertRaises(SystemExit):
                link.contract(bad, "byte_at", "ByteAt", "pos")

    def package(self, size, contracts, goals):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        tree = Path(tmp.name) / "tree"
        tree.mkdir()
        (tree / "antt-project.json").write_text(json.dumps({"axioms": link.AXIOMS}))
        target = Path(tmp.name) / "linked"
        modules = port.NATIVE[:size]
        self.assertIn(modules, port.LINKABLE)
        link.prepare(tree, target, modules)
        specs = (target / "specs/Lib.antt").read_text()
        for module in modules:
            self.assertEqual(specs.count(f"pub mod {module}\n"), 1)
        count = 0
        for path in (link.RATTLE / "src/lexer").glob("*.rt"):
            source = (target / "src/lexer" / path.name).read_text()
            count += source.count("    ensures model {")
            plain = "".join(
                line for line in source.splitlines(keepends=True)
                if not line.startswith(("    ensures model {", "ghost { use Rattle.seedbed_python.specs.Native"))
            )
            self.assertEqual(plain.replace("ensures value", "ensures"), path.read_text())
        entry = (target / "src/lexer.rt").read_text()
        self.assertEqual(count + entry.count("    ensures model {"), contracts)
        self.assertEqual(
            port_runtime.erase("lexer", entry),
            port_runtime.erase("lexer", (link.RATTLE / "src/lexer.rt").read_text()),
        )
        proofs = (target / "proofs/Lib.antt").read_text()
        self.assertEqual(proofs.count("-clause-model known ="), goals)
        return target, proofs

    def test_blanks(self):
        target, proofs = self.package(3, 12, 15)
        self.assertIn("lexer-cursor-scan_blanks-returns-in_err-pos-clause-model known", proofs)
        self.assertIn("(Err known.in_err-pos.field-0)", proofs)
        self.assertIn("blanks_stop _ _ _ known.loop-pos.invariant", proofs)
        ascii_model = (target / "specs/NativeAscii.antt").read_text()
        self.assertIn("Aeneas-Std-Result as Result", ascii_model)
        self.assertNotIn("Aeneas-Std-Result as Result", (link.RATTLE / "reference/NativeAscii.antt").read_text())

    def test_utf8(self):
        target, proofs = self.package(4, 20, 29)
        for width, lemma in enumerate(("two_model", "three_model", "four_model"), 2):
            start = f"{lemma} known.args.source.now known.args.pos known.args.first "
            self.assertEqual(proofs.count(start + "None known.requires"), width - 1)
            self.assertIn(start + f"(Some (known.code.result, {width})) known.requires", proofs)
        encoding = (target / "src/lexer/encoding.rt").read_text()
        self.assertIn("ensures model { reference.Bom source.now result }", encoding)
        self.assertIn("ensures model { reference.Decode source.now pos result }",
                      (target / "src/lexer/name.rt").read_text())

    def test_source_text(self):
        target, proofs = self.package(5, 21, 31)
        src = (target / "src/lexer/encoding.rt").read_text()
        self.assertIn("ensures model { textRef.CheckText source.now result }", src)
        self.assertIn("success_model known.args.source.now", proofs)
        self.assertIn("error_model known.args.source.now known.in_err-pos.field-0", proofs)
        self.assertIn("earlier known.args.source.now 0 known.loop-pos.pos", proofs)

    def test_ascii_block(self):
        target, proofs = self.package(6, 22, 33)
        src = (target / "src/lexer/ascii.rt").read_text()
        self.assertIn("ensures model { blockRef.AsciiBlock source.now pos result }", src)
        self.assertIn("lexer-ascii-ascii_block-returns-then-len-lt32-clause-model known", proofs)
        self.assertIn("(block_done known.args.source.now known.args.pos", proofs)
        self.assertEqual(proofs.count("block_model known.args.source.now known.args.pos"), 2)

    def test_public_tokenizer(self):
        target, proofs = self.package(7, 23, 34)
        source = (target / "src/lexer.rt").read_text()
        self.assertEqual(source.count("ghost { use Rattle.seedbed_python.specs.NativeEntry as entryRef };"), 1)
        original = (link.RATTLE / "src/lexer.rt").read_text()
        for line in original.splitlines():
            if line.startswith("ghost {"):
                self.assertEqual(source.splitlines().count(line), 1)
        self.assertIn("entryRef.Rejects source.now e", source)
        self.assertIn("reject_model known.args.source.now known.in_err-check_text.field-0", proofs)
        self.assertIn("known.check_text.ensures.value, known.in_err-check_text.is", proofs)
        self.assertIn("is_line-end as is_line_end", (target / "specs/NativeAscii.antt").read_text())
