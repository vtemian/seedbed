from __future__ import annotations

import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import build


class ReleaseTests(unittest.TestCase):
    def test_isolates_cargo_flags_and_profile_output(self) -> None:
        flag = "-Cprofile-use=/a path/merged.profdata"
        inherited = {
            "LLVM_PROFILE_FILE": "old.profraw",
            "CARGO_ENCODED_RUSTFLAGS": "-Ctarget-cpu=native",
            "RUSTFLAGS": "-Cprofile-generate",
        }
        with patch.dict(os.environ, inherited):
            env = build.environment(flag)
        self.assertNotIn("LLVM_PROFILE_FILE", env)
        self.assertNotIn("RUSTFLAGS", env)
        self.assertEqual(env["CARGO_ENCODED_RUSTFLAGS"], flag)

    def test_requires_training_files(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "empty"):
            build.exercise(Path("target"), "host", [])

    def test_rejects_skipped_training_inputs(self) -> None:
        with patch("build.subprocess.run") as run:
            run.return_value.stdout = "accepted\ta.py\nfiles\t1\nbytes\t8\ntokens\t4\n"
            with self.assertRaisesRegex(RuntimeError, "b.py"):
                build.exercise(Path("target"), "host", [Path("a.py"), Path("b.py")])

    def test_rejects_empty_training_data(self) -> None:
        with patch("build.subprocess.run") as run:
            run.return_value.stdout = "accepted\ta.py\nfiles\t1\nbytes\t0\ntokens\t1\n"
            with self.assertRaisesRegex(RuntimeError, "empty"):
                build.exercise(Path("target"), "host", [Path("a.py")])

    def test_never_uses_an_old_profile(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            (work / "stale.profraw").touch()
            with patch("build.profdata_tool"), patch("build.exercise"), patch("build.cargo") as cargo:
                with self.assertRaisesRegex(RuntimeError, "no profiles"):
                    build.build("host", work, [Path("a.py")], False)
                cargo.assert_called_once()

    def test_checks_the_optimized_output_before_testing(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            def exercise(target: Path, host: str, paths: list[Path]) -> str:
                if target == work:
                    (work / "raw" / "input.profraw").touch()
                    return "before"
                return "after"

            with (
                patch("build.profdata_tool"),
                patch("build.subprocess.run"),
                patch("build.cargo") as cargo,
                patch("build.exercise", exercise),
            ):
                with self.assertRaisesRegex(RuntimeError, "changed"):
                    build.build("host", work, [Path("a.py")], True)
                self.assertEqual(cargo.call_count, 2)
