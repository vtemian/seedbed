import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import port_runtime as runtime


class SharedSource(unittest.TestCase):
    def test_token_kind_comparisons_use_the_trait_with_an_equality_contract(self):
        for path, body, _ in runtime.sources():
            with self.subTest(path=path):
                production = body.partition(runtime.TESTS)[0]
                self.assertNotRegex(production, r"[!=]=\s*TokenKind::")

    def test_keep_executable_tokens_and_tests(self):
        body = """{
    let mut i = 0;
    if source[i] == b'}' { i += 1; }
    i
}

#[cfg(test)]
mod tests { fn test() { assert_eq!("ghost {", "ghost {"); } }
"""
        signature = "pub fn first(source: &[u8]) -> usize\n"
        text = """#![dialect(Rattle)]

ghost { from native.List use get_or };

#[inline]
#[total]
""" + signature + """    requires { source.now ≠ [] }
    ensures bound { result ≤ 1 }
""" + body
        self.assertEqual(runtime.erase("lexer/ascii", text).strip(),
                         ("#[inline]\n\n" + signature + body).strip())

    def test_erase_termination_and_panic_clauses(self):
        signature = "fn next(n: usize) -> usize\n"
        body = "{ n + 1 }\n"
        text = signature + """    ensures { result ≡ n + 1 }
    total_if { ⊤ }
    panics_only_if {
        n ≡ 18446744073709551615
    }
""" + body
        self.assertEqual(runtime.erase("other", text), signature + body)

    def test_refuse_unrecognized_erasure(self):
        with self.assertRaises(ValueError):
            runtime.erase("lib", '#![targets("aarch64-linux")]\n')
        for text in (
            "#[cfg(unix)]\nfn f() {}",
            "/* ghost */ fn f() {}",
            "fn f() {\nghost { use x };\n}",
            "ghost { use x; fn f() {} };\n",
            "fn f()\n    ensures { True }",
            "fn f() {\n    total_if { ⊤ }\n}",
            "panics_only_if { ⊥ }\nfn f() {}",
            "fn f()\n    panics_only_if { ⊥ } {}",
            "#[total]\n",
            "#[cfg(test)]\nmod tests {}\nfn f() {}",
        ):
            with self.subTest(text=text), self.assertRaises(ValueError):
                runtime.erase("other", text)

    def test_charon_must_see_current_library(self):
        with tempfile.TemporaryDirectory() as work, patch.object(runtime, "SOURCE", Path(work) / "src"):
            runtime.SOURCE.mkdir()
            lib = runtime.SOURCE / "lib.rt"
            lib.write_text(runtime.DIRECTIVES["lib"] + "\nfn f() {}\n")
            model = Path(work) / "model"
            runtime.project(model)
            file = dict(name={"Local": "src/lib.rs"}, crate_name="seedbed_python",
                        contents=(model / "src/lib.rs").read_text())
            crate = dict(crate_name="seedbed_python", files=[file], preset="Aeneas",
                         target_information=[{"key": runtime.TARGET}])
            llbc = model / "seedbed_python.llbc"
            llbc.write_text(json.dumps({"translated": crate}))
            runtime.check_inputs(model)
            file["contents"] = ""
            llbc.write_text(json.dumps({"translated": crate}))
            with self.assertRaisesRegex(ValueError, "disagrees with Charon"):
                runtime.check_inputs(model)
            lib.write_text(lib.read_text() + "\n")
            with self.assertRaisesRegex(ValueError, "changed source"):
                runtime.check_inputs(model)

    def test_build_uses_charon_input_and_dialect_headers(self):
        with tempfile.TemporaryDirectory() as work, patch.object(runtime, "SOURCE", Path(work) / "src"):
            root = Path(work)
            (root / "BUILD.bazel").write_text("unchanged")
            for kind in ("examples", "tests", "fresh"):
                (root / kind).mkdir()
            inputs = {Path("lib.rs"): b"\nmod foo;\n", Path("foo.rs"): b"fn test() {}\n"}
            target = root / "fresh"
            runtime.erased_package(inputs, target)
            self.assertEqual((target / "BUILD.bazel").read_text(), "unchanged")
            self.assertEqual((target / "src/lib.rt").read_bytes(),
                             runtime.DIRECTIVES["lib"].encode() + inputs[Path("lib.rs")])
            self.assertEqual((target / "src/foo.rt").read_bytes(), inputs[Path("foo.rs")])
            self.assertFalse((target / "specs").exists())

    def test_compare_uses_same_driver_path_and_validates_every_output(self):
        with tempfile.TemporaryDirectory() as work, patch.object(runtime, "SOURCE", Path(work) / "python/src"):
            source = Path(work) / "python"
            source.mkdir()
            label = '":seedbed_python"'
            build = '    rattle_binary(deps = [' + label + '])\n'
            (source / "BUILD.bazel").write_text(build)
            for directory in ("examples", "tests"):
                (source / directory).mkdir()
            variants = []
            output = source.parent / "bazel-bin/python"

            def run(args, cwd, check):
                package = args[-1].split(":")[0].removeprefix("//python/")
                config = (source / package / "BUILD.bazel").read_text()
                variants.append((package, config))
                folder = output / package
                folder.mkdir(parents=True, exist_ok=True)
                for name in runtime.PROGRAMS:
                    for suffix in ("", ".verdict"):
                        (folder / (name + suffix)).write_bytes(name.encode())
                    cache = folder / f"{name}.verdict.cache"
                    cache.mkdir(exist_ok=True)
                    (cache / "Quoted-seedbed_python.oantt").write_bytes(b"module")
                    (cache / "Quoted-seedbed_python.piece'1.oantt").write_bytes(b"body")

            with patch.object(runtime, "check_inputs", return_value={}), patch("builtins.print"), \
                    patch.object(runtime.subprocess, "run", run):
                runtime.compare(source, source, 1)
            package = variants[0][0]
            self.assertEqual(variants, [
                (package, build.replace(label, '"//python:seedbed_python"')), (package, build),
            ])
            (output / package / "tree").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "verdict differs"):
                runtime.checked_outputs(output / package)
            (output / package / "bench.verdict.axioms").write_text("unexpected")
            with self.assertRaisesRegex(ValueError, "conditional verdict"):
                runtime.checked_outputs(output / package)

    def test_require_the_whole_quoted_mir(self):
        with tempfile.TemporaryDirectory() as work, patch.object(runtime, "PROGRAMS", ("bench",)):
            root = Path(work)
            (root / "bench").write_bytes(b"same")
            (root / "bench.verdict").write_bytes(b"same")
            cache = root / "bench.verdict.cache"
            cache.mkdir()
            with self.assertRaisesRegex(ValueError, "missing quoted"):
                runtime.checked_outputs(root)
            (cache / "Quoted-seedbed_python.oantt").write_bytes(b"module")
            part = cache / "Quoted-seedbed_python.piece'34.oantt"
            part.write_bytes(b"body")
            original = runtime.checked_outputs(root)
            dependency = cache / "Quoted-other.oantt"
            dependency.write_bytes(b"unexpected")
            with self.assertRaisesRegex(ValueError, "changed quoted"):
                runtime.compare_outputs(original, runtime.checked_outputs(root))
            dependency.unlink()
            part.write_bytes(b"different")
            with self.assertRaisesRegex(ValueError, "changed quoted"):
                runtime.compare_outputs(original, runtime.checked_outputs(root))
            part.unlink()
            with self.assertRaisesRegex(ValueError, "changed quoted"):
                runtime.compare_outputs(original, runtime.checked_outputs(root))
