import unittest

from ledger import EMPTY, HEADER, report


class CoverageTests(unittest.TestCase):
    row = "op\tSpec.Rust.read\tseedbed_rust.read\tseedbed_rust.read_spec\tread,eof"

    def test_tracks_each_stage_and_includes_pending_alternatives(self):
        partial = "next\tSpec.Rust.next\t-\t-\t-"
        result = report(["op", "next", "other"], f"{self.row}\n{partial}", {"read", "eof"}, None)
        self.assertEqual(result.splitlines(), [HEADER, self.row, partial, "\t".join(("other", *EMPTY))])

    def test_rejects_unverifiable_claims(self):
        for row in [self.row.replace("op", "other"), self.row + "\n" + self.row,
                    self.row.replace("Spec.Rust", "Proofs.Rust"), self.row.replace("read_spec", "next_spec"),
                    self.row.replace("eof", "read"), self.row.replace("eof", "skipped")]:
            with self.subTest(row=row), self.assertRaises(ValueError):
                report(["op"], row, {"read", "eof"}, None)

    def test_completed_work_cannot_disappear(self):
        prior = report(["op"], self.row, {"read", "eof"}, None)
        for row in ["", self.row.replace(",eof", ""), self.row.replace("Spec.Rust.read", "Spec.Rust.next")]:
            with self.subTest(row=row), self.assertRaises(ValueError):
                report(["op"], row, {"read", "eof"}, prior)
        with self.assertRaises(ValueError):
            report([], "", set(), prior)
