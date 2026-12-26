import dataclasses
import typing
from dataclasses import InitVar
from functools import singledispatch
from typing import TYPE_CHECKING, TypeVar

a: "int" | None
b: int | "str" | None = None
c = list["int" | None]
d = typing.cast("int" | None, 1)
e: typing.TypeAlias = "int" | None
f = "int" | None
g = TypeVar("g", bound="int" | None)
h: b"x" | int
i: typing.Literal["a" | 1]


def j(x: "int" | None) -> "int" | None:
    y: "int" | None = None


if TYPE_CHECKING:
    k: "int" | None



@singledispatch
def n(x):
    pass


@n.register
def _(x: "int" | None):
    pass


@dataclasses.dataclass
class O:
    p: InitVar["int" | None]
    q: InitVar["int" | None] | None = None
