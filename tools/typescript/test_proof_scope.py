from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from tools.check_grammar import check_proofs, check_theorems, python_theorems


class ProofScopeTests(unittest.TestCase):
    def test_typescript_theorems_cannot_satisfy_python_checks(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            proofs = Path(directory) / "lean" / "Proofs"
            parser = proofs / "TypeScript" / "Parser"
            parser.mkdir(parents=True)
            headline = "theorem parse_file_correct : True := by trivial\n"
            rule = "theorem parse_file_spec : True := by trivial\n"
            (proofs / "TypeScript.lean").write_text(headline)
            (parser / "File.lean").write_text(rule)
            required = Path(directory) / "theorems.txt"
            required.write_text("parse_file_correct\n")

            names = python_theorems(proofs)
            self.assertEqual(names, set())
            missing = check_theorems(names, required, required.name)
            unproved = check_proofs(["file"], names, set(), "pending_proofs.txt")
            self.assertIn("parse_file_correct", "\n".join(missing))
            self.assertIn("parse_file_spec", "\n".join(unproved))

            (proofs / "Parser").mkdir()
            (proofs / "Parser" / "File.lean").write_text(headline + rule)
            names = python_theorems(proofs)
            self.assertEqual(check_theorems(names, required, required.name), [])
            self.assertEqual(check_proofs(["file"], names, set(), "pending_proofs.txt"), [])
