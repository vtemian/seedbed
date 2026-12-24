import ast
from collections import UserDict
from typing import Optional

import pkg


def one(a: dict[str, int], b: list[int]) -> dict[str, list]:
    held: dict = {}
    return held


def two(a: "dict[str, int]", b: dict | None, c: Optional[list]) -> tuple:
    return ()


def three(node: ast.Dict, items: ast.List, other: pkg.dict, *rest: UserDict) -> set:
    return set()


def four(dict, list=None, *, x=lambda: dict) -> None:
    pass


class List:
    pass


def five(items: List) -> "a list of things":
    return items
