import typing
import collections.abc
import pathlib
import unknown_module
from typing import Any, Annotated, Literal, Optional, Union

Alias = int


class Local:
    pass


def f(a: int = None, /, b: str = None, *, c: "int" = None, d: "Optional[int]" = None):
    pass


def g(a: Alias = None, b: Local = None, c: pathlib.Path = None, d: unknown_module.T = None):
    pass


def h(a: "int | str" = None, b: "int" | None = None, c: "int" | str = None):
    pass


def i(a: Literal["a b"] = None, b: Literal["c-d"] = None, c: Literal["None"] = None):
    pass


def j(a: Union["int", "None"] = None, b: Union["int", str] = None, c: list["int"] = None):
    pass


def k(a: object = None, b: collections.abc.Hashable = None, c: typing.Any = None):
    pass


def l(a: Annotated["int", 1] = None, b: Annotated[Any, 1] = None, c: Union = None):
    pass


def m(*args: int, x: int, y: int = 1, z: None = None, **kwargs: int):
    pass


n = lambda x=None: x
o: "Callable[[int], None]"
p: int = None
