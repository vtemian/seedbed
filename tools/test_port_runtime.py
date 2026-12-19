import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import port_runtime as runtime


class SharedSource(unittest.TestCase):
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

    def test_refuse_unrecognized_erasure(self):
        with self.assertRaises(ValueError):
            runtime.erase("lib", '#![targets("aarch64-linux")]\n')
        for text in (
            "#[cfg(unix)]\nfn f() {}",
            "/* ghost */ fn f() {}",
            "fn f() {\nghost { use x };\n}",
            "ghost { use x; fn f() {} };\n",
            "fn f()\n    ensures { True }",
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
