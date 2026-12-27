from __future__ import annotations

import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from tools.typescript import profile_build as profile


class ProfileTests(unittest.TestCase):
    def test_training_is_limited_to_tracked_typescript_inputs(self) -> None:
        files = "b.d.cts\0a.tsx\0c.d.mts\0d.ts\0cases.tsv\0"
        with patch.object(profile.subprocess, "check_output", return_value=files) as run:
            self.assertEqual(profile.training_paths(), ["a.tsx", "b.d.cts", "c.d.mts", "d.ts"])
        self.assertEqual(run.call_args.args[0][:3], ["git", "ls-files", "-z"])

    def test_keeps_the_first_check_and_both_offsets_but_ignores_time(self) -> None:
        rows = "a.ts\t18\tok\nb.tsx\t25\tcheck\t132\t7\t13\n"
        with patch.object(profile.subprocess, "check_output", return_value=rows):
            verdicts = profile.exercise(Path("target"), "host", ["a.ts", "b.tsx"])
        self.assertEqual(verdicts, ["ok", "check\t132\t7\t13"])

    def test_missing_files_or_unexpected_refusals_stop_training(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "empty"):
            profile.exercise(Path("target"), "host", [])
        for row in ("", "a.ts\t1\tcheck\t132", "b.ts\t0\tok", "a.ts\t1\tsyntax\t1", "a.ts\t3\tlimit\tdepth"):
            with self.subTest(row=row), patch.object(profile.subprocess, "check_output", return_value=row):
                with self.assertRaises(RuntimeError):
                    profile.exercise(Path("target"), "host", ["a.ts"])

    def test_profile_must_be_fresh_and_the_diagnostic_must_match(self) -> None:
        work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (work / "stale.profraw").touch()
        self.enterContext(patch.object(profile, "profdata_tool"))
        self.enterContext(patch.object(profile.subprocess, "run"))
        cargo = self.enterContext(patch.object(profile, "cargo"))
        exercise = self.enterContext(patch.object(profile, "exercise"))
        with self.assertRaisesRegex(RuntimeError, "no profiles"):
            profile.build("host", work, ["a.ts"])
        cargo.assert_called_once()

        def run(target: Path, host: str, paths: list[str]) -> list[str]:
            if target == work / "next":
                (target / "raw" / "data.profraw").touch()
                return ["check\t132\t7\t13"]
            return ["check\t132\t7\t14"]

        (work / "next").mkdir()
        exercise.side_effect = run
        with self.assertRaisesRegex(RuntimeError, "a.ts"):
            profile.build("host", work / "next", ["a.ts"])
