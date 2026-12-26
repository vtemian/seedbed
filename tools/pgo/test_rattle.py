import os
import subprocess
import unittest
from collections import Counter
from pathlib import Path

import rattle


class Training(unittest.TestCase):
    def test_coverage(self):
        project = Path(__file__).resolve().parents[2] / "rattle/python"
        inherited = {"COVERAGE", "TRAIN_REPETITIONS", "MAKEFLAGS", "MFLAGS", "MAKELEVEL", "MAKEOVERRIDES"}
        env = {k: v for k, v in os.environ.items() if k not in inherited}
        for tree, args, expected, repetitions in [
            ("", [], 70, 0),
            ("/counter", [], 98, 0),
            ("/counter", ["COVERAGE=95"], 95, 0),
            ("/counter", ["TRAIN_REPETITIONS=1"], 98, 1),
            ("", ["COVERAGE=80", "TRAIN_REPETITIONS=1"], 80, 1),
        ]:
            with self.subTest(tree=tree, args=args):
                commands = subprocess.check_output(
                    ["make", "-n", "-C", project, "train", f"COUNTER_TREE={tree}", *args],
                    text=True, env=env,
                )
                self.assertIn(f'--coverage "{expected}"', commands)
                self.assertEqual(commands.count(f'--repetitions "{repetitions}"'), 2 if tree else 1)
                self.assertEqual("rattle_blocks.py" in commands, bool(tree))


class CallProfile(unittest.TestCase):
    caller = b"seedbed_python::lexer::lex_quoted"
    callee = b"seedbed_python::lexer::string::character_end"

    def test_only_plain_symbols(self):
        names = rattle.symbols([
            b"0040 T _start", b"0050 T " + self.caller, b"0070 t " + self.callee,
            b"0090 T seedbed_python::tree::impl-Tree::push", b"00a0 T seedbed_python::f#0001",
        ])
        self.assertEqual(names, {b"_start": 64, self.caller: 80, self.callee: 112})
        with self.assertRaises(ValueError):
            rattle.symbols([b"0040 T _start", b"0050 T _start"])

    def test_entry_addresses_after_relocation(self):
        names = {b"_start": 64, self.caller: 80, self.callee: 112}
        trace = [
            b"Trace 0: 0xff [0/1040/0/0] _start",
            b"Trace 0: 0xff [0/1050/0/0] " + self.caller,
            b"Trace 0: 0xff [0/1070/0/0] " + self.callee,
            b"Trace 0: 0xff [0/105a/0/0] " + self.caller,
            b"Trace 0: 0xff [0/1080/0/0]",
            b"Trace 0: 0xff [0/1070/0/0] " + self.callee,
        ]
        self.assertEqual(rattle.edges(trace, names), {(self.caller, self.callee): 1})
        for bad in (trace[:2], trace[1:], trace + [b"error"]):
            with self.assertRaises(ValueError):
                rattle.edges(bad, names)

    def test_hot_fraction_and_ids(self):
        counts = Counter({(self.caller, self.callee): 7, (self.callee, self.caller): 3})
        self.assertEqual(rattle.profile(counts), "c 4955fd6ff9190153 ae2d1b9570168984\n")
        counts[self.callee, self.caller] += 1
        self.assertEqual(len(rattle.profile(counts).splitlines()), 2)

    def test_require_the_whole_training_set(self):
        path = Path(__file__)
        valid = [f"accepted\t{path}", "files\t1", f"bytes\t{path.stat().st_size}", "tokens\t4"]
        rattle.check_training([path], valid)
        for bad in ([], valid[1:], valid[:-1], [*valid[:-1], "tokens\t0"], valid * 2):
            with self.assertRaises(ValueError):
                rattle.check_training([path], bad)

    def test_validate_all_four_stages_before_using_a_trace(self):
        path = Path(__file__)
        totals = [f"accepted\t{path}", "files\t1", f"bytes\t{path.stat().st_size}", "tokens\t4"]
        row = "rep\t7\t5\t2\t14"
        rattle.check_training([path], [*totals, row], 1)
        for timings in ([], [row, row], [row + "\t1"], [row[:-3]], [row.replace("7", "0")], ["other"]):
            with self.assertRaises(ValueError):
                rattle.check_training([path], totals + timings, 1)
        with self.assertRaises(ValueError):
            rattle.check_training([path], [*totals, row])

    def test_selectable_coverage(self):
        counts = Counter({(self.caller, self.callee): 94, (self.callee, self.caller): 6})
        for percent in (1, 70, 94):
            self.assertEqual(rattle.profile(counts, percent), rattle.profile(counts))
        for percent in (95, 100):
            self.assertEqual(len(rattle.profile(counts, percent).splitlines()), 2)
        for percent in (0, 101):
            with self.assertRaises(ValueError):
                rattle.profile(counts, percent)
