from __future__ import annotations

import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from tools.typescript.check_layouts import layout_outputs as output


class LayoutOutputTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.shard = output.PROOFS / "FullCheckOrdinary00.lean"
        self.sources = dict.fromkeys(output.FIXED | {self.shard}, b"body\n")

    def index(self, paths):
        return b"".join(os.fsencode(path) + b"\0" for path in sorted(paths))

    def test_check_does_not_restore_stale_or_missing_files(self):
        output.sync(self.root, self.sources, True)
        file = self.root / self.shard
        file.write_bytes(b"body\r\n")
        with self.assertRaisesRegex(ValueError, "FullCheckOrdinary00"):
            output.sync(self.root, self.sources, False)
        self.assertEqual(file.read_bytes(), b"body\r\n")
        file.unlink()
        with self.assertRaisesRegex(ValueError, "FullCheckOrdinary00"):
            output.sync(self.root, self.sources, False)
        self.assertFalse(file.exists())

    def test_write_only_changes_stale_files(self):
        output.sync(self.root, self.sources, True)
        host = self.root / output.HOST
        os.utime(host, (100, 100))
        file = self.root / self.shard
        file.write_bytes(b"stale\n")
        output.sync(self.root, self.sources, True)
        self.assertEqual(host.stat().st_mtime, 100)
        self.assertEqual(file.read_bytes(), b"body\n")

    def test_obsolete_proof_blocks_write_without_deleting_anything(self):
        output.sync(self.root, self.sources, True)
        old = self.root / output.PROOFS / "FullCheckOrdinary100.lean"
        old.write_bytes(b"prior\n")
        updated = {**self.sources, output.HOST: b"new\n"}
        for write in (False, True):
            with self.assertRaisesRegex(ValueError, "FullCheckOrdinary100"):
                output.sync(self.root, updated, write)
        self.assertEqual(old.read_bytes(), b"prior\n")
        self.assertEqual((self.root / output.HOST).read_bytes(), b"body\n")

    def test_check_ignores_handwritten_neighbors(self):
        output.sync(self.root, self.sources, True)
        note = output.PROOFS / "FullCheckOrdinaryHelpers.lean"
        (self.root / note).write_bytes(b"extra\n")
        index = self.index(set(self.sources) | {note})
        with patch.object(output.subprocess, "check_output", return_value=index):
            output.sync(self.root, self.sources, False)

    def test_index_reports_missing_untracked_and_unstaged_paths(self):
        paths = set(self.sources)
        missing = paths - {self.shard}
        with patch.object(output.subprocess, "check_output", return_value=self.index(missing)):
            with self.assertRaisesRegex(ValueError, "Untracked"):
                output.tracked(self.root, paths, False)
        with patch.object(output.subprocess, "check_output", return_value=self.index(paths)):
            with self.assertRaisesRegex(ValueError, "Obsolete"):
                output.tracked(self.root, missing, False)
        with patch.object(output.subprocess, "check_output",
                          side_effect=[self.index(paths), self.index([self.shard])]):
            with self.assertRaisesRegex(ValueError, "differ from the index"):
                output.tracked(self.root, paths, True)

    def test_rustfmt_receives_complete_sources_on_stdin(self):
        sources = dict.fromkeys(self.sources, "raw\n")
        with patch.object(output.subprocess, "check_output", return_value=b"formatted\n") as fmt:
            result = output.render(self.root, sources)
        self.assertEqual(result[output.HOST], b"formatted\n")
        self.assertEqual(result[self.shard], b"raw\n")
        self.assertEqual(fmt.call_count, 2)
        for args, kwargs in fmt.call_args_list:
            self.assertEqual(args[0][0], "rustfmt")
            self.assertIn("rustfmt.toml", args[0])
            self.assertEqual(kwargs["cwd"], self.root)
            self.assertEqual(kwargs["input"], b"raw\n")
