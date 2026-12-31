import argparse
import re
import sys
from pathlib import Path

from reference import digest

VERSION = "17.0.0"
SHA256 = "24c7fed1195c482faaefd5c1e7eb821c5ee1fb6de07ecdbaa64b56a99da22c08"
PROPERTIES = ("XID_Start", "XID_Continue")


def intervals(text: str, prop: str) -> list[tuple[int, int]]:
    if prop not in PROPERTIES:
        raise ValueError(f"unknown Unicode property {prop}")
    pairs = []
    for line in text.splitlines():
        field, _, name = line.partition("#")[0].partition(";")
        if name.strip() != prop:
            continue
        bounds = re.fullmatch(r"([0-9A-F]{4,6})(?:\.\.([0-9A-F]{4,6}))?", field.strip())
        if not bounds:
            raise ValueError(f"invalid Unicode interval {field}")
        lo, hi = int(bounds[1], 16), int(bounds[2] or bounds[1], 16)
        if lo > hi or hi > 0x10ffff or lo <= 0xdfff and hi >= 0xd800:
            raise ValueError(f"invalid scalar bounds {field}")
        if pairs and lo <= pairs[-1][1]:
            raise ValueError(f"unordered {prop} intervals at {field}")
        if pairs and lo == pairs[-1][1] + 1:
            lo, _ = pairs.pop()
        pairs.append((lo, hi))
    if not pairs:
        raise ValueError(f"missing Unicode property {prop}")
    return pairs


def render(start, continuation) -> str:
    lines = ["namespace Spec.Rust", "", f'def unicodeVersion : String := "{VERSION}"', ""]
    for name, pairs in (("xidStartRanges", start), ("xidContinueRanges", continuation)):
        values = [f"(0x{lo:04X}, 0x{hi:04X})" for lo, hi in pairs]
        lines += [f"def {name} : List (Nat × Nat) :=", "  [" + ",\n   ".join(values) + "]", ""]
    return "\n".join([*lines, "end Spec.Rust", ""])


def generate(data: bytes) -> str:
    if digest(data) != SHA256:
        raise ValueError(f"expected Unicode {VERSION} DerivedCoreProperties.txt with SHA-256 {SHA256}")
    text = data.decode()
    return render(*(intervals(text, prop) for prop in PROPERTIES))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    sys.stdout.write(generate(args.source.read_bytes()))
