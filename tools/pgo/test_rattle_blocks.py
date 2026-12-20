import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import rattle_blocks as blocks


class BlockProfile(unittest.TestCase):
    calls = "c 0000000000000001 0000000000000002\n"
    marked = "f 0000000000000001 deadbeef c01 seedbed_python::lexer::tokenize abc123"
    plain = "f 0000000000000002 12345678 f0b"

    def setUp(self):
        self.path = Path(__file__)
        self.totals = [f"accepted\t{self.path}", "files\t1", f"bytes\t{self.path.stat().st_size}", "tokens\t10"]

    def test_append_counts_after_the_inlining_decisions(self):
        lines = [*self.totals, self.marked, self.plain]
        output = blocks.checked_profile(self.calls, [self.path], lines)
        self.assertEqual(output, self.calls + self.marked + "\n" + self.plain + "\n")

    def test_reject_incomplete_or_unrelated_training(self):
        for report in (
            [], [self.plain], [self.marked[:-1]], [self.marked.replace("c01", "001")],
            [self.marked.replace("seedbed_python", "other")], [self.marked, "unknown"],
        ):
            with self.assertRaises(ValueError):
                blocks.checked_profile(self.calls, [self.path], self.totals + report)
        for calls in ("", self.calls[:-1], self.marked + "\n", self.calls + self.plain + "\n"):
            with self.assertRaises(ValueError):
                blocks.checked_profile(calls, [self.path], self.totals + [self.marked])

    def test_failed_training_keeps_the_call_profile(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(blocks, "measure", return_value=[]):
            path = Path(folder) / "hot.txt"
            path.write_text(self.calls)
            with self.assertRaises(ValueError):
                blocks.train(path, None, None)
            self.assertEqual(path.read_text(), self.calls)

    def test_instrument_only_the_benchmark_entry_point(self):
        driver = (blocks.ROOT / "rattle/examples/bench/main.rt").read_text()
        measured = blocks.instrument(driver)
        self.assertTrue(measured.startswith(driver[:-2]))
        self.assertEqual(measured.count("base::counts::functions"), 1)
        for bad in ("", driver + driver, driver + "fn extra() {}\n"):
            with self.assertRaises(ValueError):
                blocks.instrument(bad)
