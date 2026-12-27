import hashlib
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import projects

BINARIES = {name: Path(name) for name in ("ruff", "rust", "rattle")}


class Projects(unittest.TestCase):
    def test_inventory_detects_edits_of_equal_size(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            path = root / "file.py"
            path.write_bytes(b"a")
            digest = hashlib.sha256(b"file.py\0" + hashlib.sha256(b"a").digest()).hexdigest()
            self.assertEqual(projects.inventory(root, digest), [path])
            path.write_bytes(b"b")
            with self.assertRaisesRegex(ValueError, "unexpected Python inputs"):
                projects.inventory(root, digest)

    def test_only_warmup_contains_expected_rejection_and_order_rotates(self):
        with tempfile.TemporaryDirectory() as work, patch.object(projects, "run") as run:
            folder = Path(work) / "django"
            folder.mkdir()
            valid, invalid = folder / "test.py", folder / projects.REJECT
            valid.write_text("x")
            run.side_effect = lambda binary, *_, **kw: (3 - int(binary == Path("ruff")), 10, 4)
            report = projects.compare(folder, [valid, invalid], BINARIES, 3)
            self.assertEqual(report["seedbed_tokens"], 3)
            self.assertEqual(report["rejected"], [projects.REJECT])
            self.assertEqual(len(report["samples"]["rust"]), 3)
            for call in run.call_args_list[:3]:
                self.assertEqual(call.args[1:], ([valid, invalid], [invalid], 1))
            for call in run.call_args_list[3:]:
                self.assertEqual(call.args[1:], ([valid], [], 1))
            self.assertEqual([call.args[0] for call in run.call_args_list[3::3]], list(BINARIES.values()))

    def test_wrong_workload_and_missing_peak_fail(self):
        totals = "result\t1\t2\t3\t4\n"
        peak = "VmHWM: 10 kB\n"
        for output in (totals, totals + "VmHWM: 0 kB", "reject\tf\n" + totals + peak, totals.replace("2", "1") + peak):
            with patch.object(projects.subprocess, "check_output", return_value=output), self.assertRaises(ValueError):
                projects.run("parser", ["f"], [], 2)

    def test_compact_reuses_rattle_and_orders_all_inputs_largest_first(self):
        with tempfile.TemporaryDirectory() as work, patch.object(projects.subprocess, "check_output") as run:
            folder = Path(work)
            paths = [folder / name for name in ("a.py", "b.py", "c.py")]
            for path, length in zip(paths, (1, 4, 4)):
                path.write_bytes(b"x" * length)

            def result(command, **kwargs):
                count = 6 if command == [Path("ruff")] else 9
                return f"result\t3\t9\t{count}\t12\nVmHWM: 10 kB\n"

            run.side_effect = result
            with patch.object(projects, "child_seconds", side_effect=range(16)):
                report = projects.compare(folder, paths, BINARIES, 1, compact=True)
            self.assertEqual(report["samples"]["rattle-compact"],
                             [{"ns": 12, "peak_kib": 10, "process_cpu_ns": 10**9}])
            self.assertEqual([call.args[0] for call in run.call_args_list[4:]],
                             [[Path("ruff")], [Path("rust")], [Path("rattle")], [Path("rattle"), "--compact"]])
            for call in run.call_args_list:
                self.assertEqual(call.kwargs["input"], f"{paths[1]}\n{paths[2]}\n{paths[0]}\n")

    def test_token_drift_fails(self):
        with patch.object(projects, "run", return_value=(2, 1, 1)), self.assertRaisesRegex(ValueError, "token count"):
            projects.compare(Path("."), [Path(__file__)], BINARIES, 1)

    def test_orders_are_reproducible_permutations(self):
        with tempfile.TemporaryDirectory() as work:
            paths = [Path(work) / name for name in "abcde"]
            for path, length in zip(paths, (2, 1, 4, 3, 5)):
                path.write_bytes(b"x" * length)
            for order, names in [("path", "abcde"), ("reverse", "edcba"), ("size", "ecdab"),
                                 ("smallest", "badce"), ("alternating", "ebcad")]:
                self.assertEqual("".join(p.name for p in projects.ordered(paths, order)), names)
            for count in range(6):
                for order in projects.ORDERS:
                    self.assertCountEqual(projects.ordered(paths[:count], order), paths[:count])
            shuffled = projects.ordered(paths, "shuffle", 42)
            self.assertEqual(shuffled, projects.ordered(paths, "shuffle", 42))
            self.assertNotEqual(shuffled, projects.ordered(paths, "shuffle", 43))

    def test_explicit_order_applies_to_every_driver_including_compact(self):
        with tempfile.TemporaryDirectory() as work, patch.object(projects, "run") as run:
            folder = Path(work)
            paths = [folder / name for name in ("a.py", "b.py")]
            for path in paths:
                path.write_bytes(b"x")
            run.side_effect = lambda binary, *_, **kw: (4 - 2 * int(binary == Path("ruff")), 10, 4)
            projects.compare(folder, paths, BINARIES, 1, compact=True, order="reverse")
            self.assertEqual([call.args[1] for call in run.call_args_list], [paths[::-1]] * 8)
