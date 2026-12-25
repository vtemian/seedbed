import collections.abc as abc
import typing
from typing import Sequence

a: dict[str, tuple[int, str]]
b: list[list[int]]
c: tuple[Sequence[int], int]
d: abc.Sequence[list[str] | None]
e: "list[tuple[int]]"
f: list["typing.Sequence[int]"]


def g(x: Callable[[tuple[int]], None]) -> None:
    pass
