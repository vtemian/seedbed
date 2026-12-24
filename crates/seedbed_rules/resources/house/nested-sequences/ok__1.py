from collections.abc import Sequence

from mine import list as Items

A = list
a: tuple[int, str]
b: list[dict[str, list[int]]]
c: dict[str, tuple]
d: list[list]
e: list[A]
f: Items[list[int]] | set[int]
g: "not a type ("


def h(list, tuple):
    x: list[list[int]]
    return x


class Pair:
    pass


B = B
i: list[B]
Outer = list[int] | None
j: list[Outer]


type Box[Item] = list[Item]


def pick[Value](values: list[Value]) -> None:
    pass


def local() -> None:
    type Item = list[int]


holder: list[Item]
