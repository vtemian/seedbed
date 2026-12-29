from __future__ import annotations

import unicodedata
from dataclasses import dataclass
from itertools import groupby
from operator import itemgetter
from pathlib import Path

ALIASES = Path(__file__).with_name("unicode") / "NameAliases.txt"
TANGUT = range(0x17000, 0x187F8), range(0x18D00, 0x18D09)


def names() -> dict[str, int]:
    if unicodedata.unidata_version != "16.0.0":
        raise ValueError("use the pinned Python oracle for Unicode 16.0.0")
    result = {}
    for code in range(0x110000):
        name = unicodedata.name(chr(code), None)
        if name is not None:
            result[name] = code

    for block in TANGUT:
        for code in block:
            result[f"TANGUT IDEOGRAPH-{code:X}"] = code

    for line in ALIASES.read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            point, alias, _ = line.split(";")
            result[alias] = int(point, 16)
    for name, code in result.items():
        if name != name.upper() or not name.isascii() or unicodedata.lookup(name) != chr(code):
            raise ValueError(f"unexpected character name {name!r} for U+{code:04X}")
    return result


@dataclass(frozen=True)
class State:
    final: bool
    edges: tuple[tuple[int, int], ...]


def minimize(words: list[bytes]) -> tuple[int, list[State]]:
    ids: dict[State, int] = {}

    def intern(group: list[bytes], depth: int) -> int:
        final = len(group[0]) == depth
        edges = tuple(
            (byte, intern(list(children), depth + 1))
            for byte, children in groupby(group[1:] if final else group, itemgetter(depth))
        )
        return ids.setdefault(State(final, edges), len(ids))

    root = intern(sorted(words), 0)
    return root, list(ids)


@dataclass(frozen=True)
class Table:
    root: int
    first_nonfinal: int
    edges: list[int]


def first_clear_bit(bits: int) -> int:
    return ((bits + 1) & ~bits).bit_length() - 1


def build(words: list[bytes]) -> Table:
    root, states = minimize(words)
    bases = [0] * len(states)
    taken = 1
    occupied = 0
    for final in (True, False):
        if not final:
            first_nonfinal = taken.bit_length()
            taken = (1 << first_nonfinal) - 1
        group = (i for i, state in enumerate(states) if state.final == final)
        for i in sorted(group, key=lambda i: -len(states[i].edges)):
            blocked = taken
            for byte, _ in states[i].edges:
                blocked |= occupied >> byte
            base = first_clear_bit(blocked)
            bases[i] = base
            taken |= 1 << base
            for byte, _ in states[i].edges:
                occupied |= 1 << (base + byte)

    edges = [0] * occupied.bit_length()
    for base, state in zip(bases, states, strict=True):
        for byte, target in state.edges:
            edges[base + byte] = bases[target] * 256 + byte
    return Table(bases[root], first_nonfinal, edges)
