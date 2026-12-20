from __future__ import annotations

import argparse
import hashlib
import sys
from pathlib import Path

VERSION = "15.1.0"
SHA256 = "f55d0db69123431a7317868725b1fcbf1eab6b265d756d1bd7f0f6d9f9ee108b"


def ranges(text: str, prop: str) -> list[tuple[int, int]]:
    if prop not in {"ID_Start", "ID_Continue"}:
        raise ValueError(f"Unknown property {prop}")
    rows = []
    for line in text.splitlines():
        field, _, name = line.partition("#")[0].partition(";")
        if name.strip() != prop:
            continue
        first, separator, last = field.strip().partition("..")
        low, high = int(first, 16), int(last if separator else first, 16)
        if not 0 <= low <= high <= 0x10FFFF or (rows and low <= rows[-1][1]):
            raise ValueError(f"Invalid {prop} range {field.strip()}")
        if rows and low == rows[-1][1] + 1:
            rows[-1] = rows[-1][0], high
        else:
            rows.append((low, high))
    return rows


def generate(data: bytes) -> str:
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError(f"Expected Unicode {VERSION} DerivedCoreProperties.txt with SHA256 {SHA256}")
    text = data.decode("utf-8")
    lines = ["namespace Spec.TypeScript", "", f'def unicodeVersion : String := "{VERSION}"', ""]
    for prop, name in [("ID_Start", "idStartRanges"), ("ID_Continue", "idContinueRanges")]:
        values = [f"(0x{low:04X}, 0x{high:04X})" for low, high in ranges(text, prop)]
        lines.extend([f"def {name} : List (Nat × Nat) :=", "  [" + ",\n   ".join(values) + "]", ""])
    return "\n".join([*lines, "end Spec.TypeScript", ""])


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("path", type=Path, metavar="PATH")
    args = parser.parse_args()
    try:
        sys.stdout.write(generate(args.path.read_bytes()))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
