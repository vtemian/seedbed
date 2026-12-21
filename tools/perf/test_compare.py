from __future__ import annotations

import io
import json
import subprocess
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

import compare


def sample(time=10):
    return [Path("a.py")], 8, 4, [[1, 2, 3, time] for _ in range(compare.REPETITIONS)]


def report(scale):
    return {
        "dhatFileVersion": 2,
        "mode": "heap",
        "tu": "instrs",
        "te": 1000 * scale,
        "pps": [{"tbk": 3 * scale, "tb": 10 * scale}, {"tbk": 1, "tb": 5}],
    }


class ComparisonTests(unittest.TestCase):
    def setUp(self):
        self.base, self.new = Path("base"), Path("new")
        self.enterContext(redirect_stdout(io.StringIO()))
        self.enterContext(redirect_stderr(io.StringIO()))
        self.enterContext(patch("compare.corpus", return_value=[Path("a.py")]))
        self.identical = self.enterContext(patch("compare.filecmp.cmp", return_value=False))
        self.run_bench = self.enterContext(patch("compare.run_seedbed", return_value=sample()))

    def test_both_orders_and_timing_overlap(self):
        self.run_bench.side_effect = [sample(10), sample(11), sample(9), sample(10)]
        self.assertEqual(compare.compare(self.base, self.new, False), 0)
        order = [call.args[0] for call in self.run_bench.call_args_list]
        self.assertEqual(order, [self.base, self.new, self.new, self.base])

    def test_consistent_slowdown_fails(self):
        self.run_bench.side_effect = [sample(10), sample(12), sample(13), sample(11)]
        self.assertEqual(compare.compare(self.base, self.new, False), 1)

    def test_identical_executables_still_check_the_workload(self):
        self.identical.return_value = True
        self.run_bench.side_effect = [sample(10), sample(12), sample(13), sample(11)]
        self.assertEqual(compare.compare(self.base, self.new, False), 0)
        self.run_bench.side_effect = [sample(), ([], 0, 0, [])]
        with self.assertRaises(ValueError):
            compare.compare(self.base, self.new, False)

    def test_workload_changes_and_incomplete_timings_fail(self):
        paths, size, tokens, reps = sample()
        for bad in [
            ([], 0, 0, []),
            ([Path("b.py")], size, tokens, reps),
            (paths, size + 1, tokens, reps),
            (paths, size, tokens - 1, reps),
            (paths, size, tokens, reps[:-1]),
            (paths, size, tokens, sample(0)[-1]),
        ]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.run_bench.side_effect = [sample(), bad]
                compare.compare(self.base, self.new, False)

    def test_profile_subtracts_startup(self):
        def run(command, *, input, **kwargs):
            path = next(part.split("=", 1)[1] for part in command if str(part).startswith("--dhat-out-file="))
            reps = int(command[-1])
            Path(path).write_text(json.dumps(report(reps + 2)))
            lines = "".join(f"accepted\t{name}\n" for name in input.splitlines())
            return subprocess.CompletedProcess(command, 0, stdout=lines + "rep\t1\t2\t3\t4\n" * reps)

        with patch("compare.subprocess.run", side_effect=run):
            self.assertEqual(
                compare.profile(self.base), {"allocations": 3, "allocated bytes": 10, "instructions": 1000}
            )

    def test_profile_rejects_skipped_input(self):
        with patch("compare.subprocess.run") as run, self.assertRaisesRegex(ValueError, "skipped"):
            run.return_value.stdout = "files\t0\n"
            compare.profile(self.base)

    def test_heap_increases_fail_independently_of_timings(self):
        base = compare.counters(report(1))
        for key in base:
            with self.subTest(key=key):
                new = {**base, key: base[key] + 1}
                with patch("compare.profile", side_effect=[base, new]):
                    self.assertEqual(compare.compare(self.base, self.new, True), int(key != "instructions"))
