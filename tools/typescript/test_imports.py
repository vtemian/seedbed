from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from check_imports import check_imports


class ImportTests(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def write(self, name: str, source: str) -> None:
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source + "\n")

    def test_requires_specification(self) -> None:
        self.assertTrue(check_imports(self.root))

    def test_accepts_specification_and_builtin_modules(self) -> None:
        self.write("Spec/TypeScript.lean", "import Spec.TypeScript.Lexical.Token")
        self.write("Spec/TypeScript/Lexical/Token.lean", "import Spec.TypeScript.Source\nimport Init\nimport Std")
        self.write("Spec/TypeScript/Source.lean", "def size := 1")
        self.assertEqual(check_imports(self.root), [])

    def test_rejects_indirect_dependencies_and_missing_modules(self) -> None:
        self.write("Spec/TypeScript/File.lean", "import Spec.TypeScript.Source")
        imports = [
            "Proofs.TypeScript.File",
            "SeedbedTypeScript.Funs",
            "SeedbedPython.Types",
            "Spec.Peg",
            "Spec.TypeScript.Missing",
            "Aeneas",
            "Std.Missing",
        ]
        header = "\n".join(f"public meta import {name}" for name in imports)
        self.write("Spec/TypeScript/Source.lean", f"module\n{header}")
        findings = check_imports(self.root)
        self.assertEqual(len(findings), len(imports))
        for name in imports:
            self.assertTrue(any("Source.lean" in issue and name in issue for issue in findings))

    def test_rejects_shadowed_builtin(self) -> None:
        self.write("Spec/TypeScript/Source.lean", "import Std.Data.HashMap")
        self.assertEqual(check_imports(self.root), [])
        self.write("Std/Data/HashMap.lean", "import SeedbedPython.Types")
        self.assertIn("Std.Data.HashMap", check_imports(self.root)[0])

    def test_rejects_malformed_header(self) -> None:
        self.write("Spec/TypeScript/Source.lean", "import ")
        self.assertIn("Source.lean", check_imports(self.root)[0])
