from __future__ import annotations

import unittest

from tools.typescript.import_unicode import generate, ranges


class UnicodeTests(unittest.TestCase):
    def test_exact_properties_and_adjacent_ranges(self) -> None:
        rows = "\n".join([
            "0030..0039 ; ID_Continue",
            "0041       ; ID_Start # A",
            "0042..005A ; ID_Start",
            "005F       ; ID_Continue",
            "0061..007A ; XID_Start",
            "007B       ; XID_Continue",
            "2EBF0..2EE5D ; ID_Start",
        ])
        self.assertEqual(ranges(rows, "ID_Start"), [(65, 90), (0x2EBF0, 0x2EE5D)])
        self.assertEqual(ranges(rows, "ID_Continue"), [(48, 57), (95, 95)])
        with self.assertRaisesRegex(ValueError, "Unknown property"):
            ranges(rows, "XID_Start")

    def test_invalid_or_unordered_intervals(self) -> None:
        for field in ["0040", "005A..005F", "0062..0061", "110000"]:
            rows = f"0041..005A ; ID_Start\n{field} ; ID_Start\n"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "Invalid ID_Start"):
                ranges(rows, "ID_Start")

    def test_check_pinned_bytes_before_decoding_or_parsing(self) -> None:
        for data in [b"", b"\xff", b"0041..005A ; ID_Start\n"]:
            with self.subTest(data=data), self.assertRaisesRegex(ValueError, "SHA256"):
                generate(data)
