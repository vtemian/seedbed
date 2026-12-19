import shutil
import tempfile
import unittest
from pathlib import Path

import link_rattle as link


class NativeAscii(unittest.TestCase):
    def test_only_ghost_changes(self):
        with tempfile.TemporaryDirectory() as work:
            target = Path(work)
            for directory in ("src", "specs", "proofs"):
                shutil.copytree(link.RATTLE / directory, target / directory)
            link.connect(target, "NativeAscii", "ascii", link.ASCII)
            path = Path("src/lexer/ascii.rt")
            generated = (target / path).read_text().splitlines(keepends=True)
            plain = "".join(
                line for line in generated
                if "ensures model" not in line and "NativeAscii as reference" not in line
            )
            self.assertEqual(plain.replace("ensures value", "ensures"), (link.RATTLE / path).read_text())
            self.assertEqual(sum("ensures model" in line for line in generated), 5)

    def test_missing_duplicate_or_partial_function(self):
        src = (link.RATTLE / "src/lexer/ascii.rt").read_text()
        for bad in ("", src + src, src.replace("#[total]", "")):
            with self.assertRaises(SystemExit):
                link.contract(bad, "byte_at", "ByteAt", "pos")
