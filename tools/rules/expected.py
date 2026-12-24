from __future__ import annotations

import ast
from collections.abc import Callable
from dataclasses import dataclass
from functools import cache
from itertools import pairwise, takewhile
from pathlib import Path


@dataclass(frozen=True)
class Difference:
    only_in: str
    source: Path
    path: str
    line: int
    message: str


Predicate = Callable[[Difference], bool]

BLOCKS = (ast.If, ast.For, ast.AsyncFor, ast.While, ast.Try, ast.TryStar, ast.With, ast.AsyncWith, ast.Match)
ENDED = "this needs a blank line above it, the block ended"


@dataclass(frozen=True)
class Sibling:
    field: str
    earlier: ast.stmt
    later: ast.stmt


def first_line(statement: ast.stmt) -> int:
    decorators = getattr(statement, "decorator_list", [])
    return decorators[0].lineno if decorators else statement.lineno


@cache
def siblings(source: Path) -> dict[int, Sibling]:
    return {
        first_line(later): Sibling(field, earlier, later)
        for node in ast.walk(ast.parse(source.read_bytes()))
        for field, value in ast.iter_fields(node)
        if isinstance(value, list) and value and isinstance(value[0], ast.stmt)
        for earlier, later in pairwise(value)
    }


@cache
def source_lines(source: Path) -> list[str]:
    return source.read_text().split("\n")


def below_the_blank(difference: Difference) -> str:
    rest = source_lines(difference.source)[difference.line :]
    return next((line.strip() for line in rest if line.strip()), "")


def blank_above_the_comments(difference: Difference) -> bool:
    above = [line.strip() for line in source_lines(difference.source)[: difference.line - 1]]
    gap = list(takewhile(lambda line: not line or line.startswith("#"), reversed(above)))
    return bool(gap) and gap[0].startswith("#") and "" in gap


def comment_in_the_gap(difference: Difference) -> bool:
    if difference.only_in == "seedbed":
        return below_the_blank(difference).startswith("#")
    return blank_above_the_comments(difference)


def decorator_below_the_blank(difference: Difference) -> bool:
    return difference.only_in == "seedbed" and below_the_blank(difference).startswith("@")


def decorated_statement(difference: Difference) -> bool:
    found = siblings(difference.source).get(difference.line)
    return difference.only_in == "seedbed" and found is not None and bool(getattr(found.later, "decorator_list", []))


def decorated_after_a_block(difference: Difference) -> bool:
    return difference.message == ENDED and decorated_statement(difference)


def list_the_reference_skips(difference: Difference) -> bool:
    found = siblings(difference.source).get(difference.line)
    return difference.only_in == "seedbed" and found is not None and found.field in ("orelse", "finalbody")


def except_star_block(difference: Difference) -> bool:
    found = siblings(difference.source).get(difference.line)
    if difference.only_in != "seedbed" or found is None:
        return False
    block = found.earlier if difference.message == ENDED else found.later
    return isinstance(block, ast.TryStar)


EXPECTED: dict[str, dict[str, Predicate]] = {
    "blank-after-def": {
        "comment-in-the-gap": comment_in_the_gap,
        "decorated-first-statement": decorator_below_the_blank,
    },
    "blank-after-return": {"decorated-next-statement": decorated_statement},
    "block-spacing": {
        "decorated-after-a-block": decorated_after_a_block,
        "except-star": except_star_block,
        "orelse-and-finalbody": list_the_reference_skips,
    },
}
