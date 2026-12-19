import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import bench_rattle as bench


class CompareBenchmarks(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.rust = Path(work.name) / "rust"
        self.rattle = Path(work.name) / "rattle"
        self.rust.touch()
        self.rattle.touch()
        self.paths = [Path("a.py"), Path("b.py")]
        self.rows = [[1, 2, 3, 4]] * bench.REPETITIONS
        self.result = (self.paths, 25, 10, self.rows)

    def test_alternating_order_and_separate_cpu_time(self):
        order = []

        def run(binary, paths):
            order.append(binary)
            self.assertEqual(paths, self.paths)
            delay = 1 if binary == self.rust else 2
            ns = delay * len(order) * 1_000_000
            rows = [[ns + i] * 4 for i in reversed(range(bench.REPETITIONS))]
            return self.paths, 25, 10, rows

        with (
            patch.object(bench, "run_seedbed", run),
            patch.object(bench, "child_seconds", side_effect=[0, 1, 1, 3, 3, 5, 5, 6] * 3),
        ):
            files, size, tokens, times = bench.measure(self.paths, self.rust, self.rattle)
        self.assertEqual(order, [self.rust, self.rattle, self.rattle, self.rust] * 3)
        self.assertEqual((files, size, tokens), (2, 25, 10))
        self.assertEqual(times[self.rust], bench.Timing([6.5] * 4, 1000))
        self.assertEqual(times[self.rattle], bench.Timing([13.0] * 4, 2000))

    def test_reject_different_work_and_missing_samples(self):
        for result in (
            (list(reversed(self.paths)), 25, 10, self.rows),
            (self.paths, 26, 10, self.rows),
            (self.paths, 25, 11, self.rows),
            (self.paths, 25, 10, self.rows[:-1]),
            (self.paths, 25, 10, [[1, 2, 3]] * bench.REPETITIONS),
            (self.paths, 25, 10, [[0, 2, 3, 4]] * bench.REPETITIONS),
        ):
            with (
                self.subTest(result=result),
                patch.object(bench, "run_seedbed", side_effect=[self.result, result]),
                self.assertRaises(SystemExit),
            ):
                bench.measure(self.paths, self.rust, self.rattle)

    def test_reject_same_program(self):
        with self.assertRaisesRegex(SystemExit, "distinct"):
            bench.measure(self.paths, self.rust, self.rust)
