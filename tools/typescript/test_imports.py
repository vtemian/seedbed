from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from check_imports import check_imports


class ImportTests(unittest.TestCase):
    shared = "Spec/Lexical/SourceCharacter.lean"

    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def write(self, name: str, source: str) -> None:
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source + "\n")

    def test_requires_specification(self) -> None:
        self.assertTrue(check_imports(self.root))
        self.write(self.shared, "import Init")
        self.assertTrue(check_imports(self.root))

    def test_accepts_specification_and_builtin_modules(self) -> None:
        self.write("Spec/TypeScript.lean", "import Spec.TypeScript.Lexical.Token")
        self.write("Spec/TypeScript/Lexical/Token.lean", "import Spec.TypeScript.Source\nimport Init\nimport Std")
        self.write("Spec/TypeScript/Source.lean", "def size := 1")
        self.assertEqual(check_imports(self.root), [])

    def test_php_imports_are_independent(self) -> None:
        self.write(self.shared, "import Init")
        self.write("Spec/TypeScript/File.lean", "import Init")
        self.assertTrue(check_imports(self.root, "PHP"))
        self.write("Spec/PHP.lean", "import Spec.PHP.Tags")
        self.write("Spec/PHP/Tags.lean", "import Std")
        self.assertEqual(check_imports(self.root, "PHP"), [])
        for module in ("SeedbedPHP.Funs", "Proofs.PHP.Source", "Spec.Lexical.SourceCharacter",
                       "Spec.TypeScript.File", "Spec.Rust.Input", "Aeneas", "Spec.PHP.Missing"):
            self.write("Spec/PHP/Tags.lean", f"import {module}")
            self.assertEqual(check_imports(self.root, "PHP"), [
                f"Spec/PHP/Tags.lean: forbidden PHP spec import {module}",
            ])
        self.assertEqual(check_imports(self.root), [])

    def test_rust_requires_its_own_specification_and_allows_shared_characters(self) -> None:
        self.write(self.shared, "import Init")
        self.write("Spec/TypeScript/Source.lean", "import Init")
        self.assertEqual(check_imports(self.root, "Rust"), ["No Lean modules found for Spec.Rust"])
        self.write("Spec/Rust.lean", "import Spec.Rust.Input")
        self.write("Spec/Rust/Input.lean", "import Spec.Lexical.SourceCharacter\nimport Std")
        self.assertEqual(check_imports(self.root, "Rust"), [])

    def test_language_specifications_are_isolated(self) -> None:
        self.write("Spec/TypeScript/Source.lean", "import Spec.Rust.Input")
        imports = ["Spec.TypeScript.Source", "SeedbedRust.Funs", "Proofs.Rust.Input", "Aeneas"]
        self.write("Spec/Rust/Input.lean", "\n".join(f"import {name}" for name in imports))
        self.assertEqual(check_imports(self.root), [
            "Spec/TypeScript/Source.lean: forbidden TypeScript spec import Spec.Rust.Input",
        ])
        self.assertCountEqual(check_imports(self.root, "Rust"), [
            f"Spec/Rust/Input.lean: forbidden Rust spec import {name}" for name in imports
        ])

    def test_css_only_imports_shared_characters_builtins_and_its_own_spec(self) -> None:
        self.write(self.shared, "import Init")
        self.write("Spec/Rust/Input.lean", "import Init")
        self.assertEqual(check_imports(self.root, "CSS"), ["No Lean modules found for Spec.CSS"])
        self.write("Spec/CSS/Run.lean", "import Spec.CSS.Input")
        self.write("Spec/CSS/Input.lean", "import Spec.Lexical.SourceCharacter\nimport Std")
        self.assertEqual(check_imports(self.root, "CSS"), [])
        imports = ["Proofs.CSS.Read", "SeedbedCSS.Funs", "Spec.Rust.Input", "Aeneas"]
        self.write("Spec/CSS/Input.lean", "\n".join(f"import {name}" for name in imports))
        self.assertCountEqual(check_imports(self.root, "CSS"), [
            f"Spec/CSS/Input.lean: forbidden CSS spec import {name}" for name in imports
        ])

    def test_only_shared_character_spec_is_allowed_and_must_exist(self) -> None:
        self.write("Spec/TypeScript/Source.lean", "import Spec.Lexical.SourceCharacter")
        self.assertIn("Spec.Lexical.SourceCharacter", check_imports(self.root)[0])
        self.write(self.shared, "import Init\nimport Std.Data.HashMap")
        self.assertEqual(check_imports(self.root), [])
        self.write("Spec/Lexical/Other.lean", "import Init")
        self.write("Spec/TypeScript/Source.lean", "import Spec.Lexical.Other")
        self.assertIn("Spec.Lexical.Other", check_imports(self.root)[0])

    def test_shared_character_spec_is_checked_even_when_unused(self) -> None:
        self.write("Spec/TypeScript/Source.lean", "import Init")
        imports = [
            "Spec.TypeScript.Source", "Spec.Lexical.SourceCharacter", "Spec.Lexical.Other",
            "Proofs.TypeScript.Source", "SeedbedTypeScript.Funs", "SeedbedPython.Types", "Aeneas",
        ]
        self.write(self.shared, "\n".join(f"import {name}" for name in imports))
        findings = check_imports(self.root)
        self.assertEqual(len(findings), len(imports))
        for name in imports:
            self.assertTrue(any(self.shared in issue and issue.endswith(name) for issue in findings))
        self.write(self.shared, "import ")
        self.assertIn("SourceCharacter.lean", check_imports(self.root)[0])
        self.write(self.shared, "import Std.Data.HashMap")
        self.write("Std/Data/HashMap.lean", "import Aeneas")
        self.assertIn("Std.Data.HashMap", check_imports(self.root)[0])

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
