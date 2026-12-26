from __future__ import annotations

from ruff_difference import Predicate, reported_twice

EXPECTED: dict[str, dict[str, Predicate]] = {"invalid-escape-sequence": {"reported-twice": reported_twice}}
