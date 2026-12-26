from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Difference:
    only_in: str
    source: Path
    path: str
    line: int
    column: int
    ours: frozenset[tuple[int, int]]
    theirs: frozenset[tuple[int, int]]
    both: frozenset[tuple[int, int]]


Predicate = Callable[[Difference], bool]


def reported_twice(difference: Difference) -> bool:
    return difference.only_in == "ruff" and (difference.line, difference.column) in difference.both


def in_a_stub_package(difference: Difference) -> bool:
    folder = difference.source.parent
    is_stub = difference.source.suffix == ".pyi"
    return is_stub and (folder / "__init__.pyi").is_file() and not (folder / "__init__.py").exists()
