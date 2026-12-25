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


Predicate = Callable[[Difference], bool]
