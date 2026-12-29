from __future__ import annotations

from itertools import batched
from pathlib import Path

import gen_tree
import unicode_names

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT / "crates/seedbed_python/src/check/unicode.rs"
BITS = 25
LANES = 5
SIZE = 128


def pages(edges: list[int]) -> list[list[int]]:
    slots = SIZE * SIZE * LANES
    if len(edges) > slots or max(edges) >= 1 << BITS:
        raise ValueError("the Unicode name automaton no longer fits")
    padded = edges + [0] * (slots - len(edges))
    words = [sum(edge << (BITS * i) for i, edge in enumerate(group))
             for group in batched(padded, LANES, strict=True)]
    return [list(page) for page in batched(words, SIZE, strict=True)]


def render(*, rattle: bool = False) -> str:
    table = unicode_names.build([name.encode("ascii") for name in unicode_names.names()])
    data = pages(table.edges)
    lines = [
        f"pub(super) const ROOT: usize = {table.root};",
        f"pub(super) const FIRST_NONFINAL: usize = {table.first_nonfinal};",
        "",
    ]
    for i, page in enumerate(data):
        lines.append(f"const PAGE_{i}: [u128; {SIZE}] = [")
        lines.extend(f"    0x{value:039_X}," for value in page)
        lines.extend(["];", ""])
    storage = "const" if rattle else "static"
    lines.append(f"pub(super) {storage} PAGES: [[u128; {SIZE}]; {SIZE}] = [")
    lines.extend(f"    PAGE_{i}," for i in range(SIZE))
    lines.append("];")
    return gen_tree.format_rust("\n".join(lines) + "\n")


if __name__ == "__main__":
    RUST.write_text(render())
