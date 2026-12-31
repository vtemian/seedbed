import json
import subprocess
import unittest

from reference import ROOT
from xid import generate, intervals, render

DATA = ROOT / "lean/Spec/Rust/UnicodeData.lean"
PROBE = r"""
import assert from "node:assert/strict"
assert.equal(process.versions.unicode, "17.0")
function ranges(pattern) {
    const pairs = []
    let start
    for (let code = 0; code <= 0x10ffff; code++) {
        if (pattern.test(String.fromCodePoint(code))) {
            start ??= code
        } else if (start !== undefined) {
            pairs.push([start, code - 1])
            start = undefined
        }
    }
    if (start !== undefined) pairs.push([start, 0x10ffff])
    return pairs
}
console.log(JSON.stringify([ranges(/\p{XID_Start}/u), ranges(/\p{XID_Continue}/u)]))
"""


class UnicodeTests(unittest.TestCase):
    def test_committed_lean_data_matches_every_code_point(self):
        data = subprocess.check_output(["node", "--input-type=module", "-e", PROBE], timeout=30)
        start, continuation = json.loads(data)
        self.assertEqual((len(start), len(continuation)), (691, 806))
        self.assertEqual(DATA.read_bytes(), render(start, continuation).encode())

    def test_merge_adjacent_intervals_only_within_the_same_property(self):
        data = "0041 ; XID_Start # A\n0042..005A ; XID_Start\n005F ; XID_Continue\n0061 ; XID_Start"
        self.assertEqual(intervals(data, "XID_Start"), [(65, 90), (97, 97)])
        self.assertEqual(intervals(data, "XID_Continue"), [(95, 95)])
        with self.assertRaises(ValueError):
            generate(data.encode())
        with self.assertRaises(ValueError):
            intervals(data, "ID_Start")

    def test_reject_missing_malformed_or_overlapping_raw_intervals(self):
        with self.assertRaises(ValueError):
            intervals("", "XID_Start")
        for field in ("0", "0041.", "005B..0041", "110000", "D800", "D7FF..E000", "0040", "005A"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                intervals(f"0041..005A ; XID_Start\n{field} ; XID_Start", "XID_Start")
