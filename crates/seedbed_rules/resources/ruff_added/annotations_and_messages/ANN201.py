import builtins
import typing
import typing as t
from typing import Annotated, Any, Optional, Union, overload, override
from typing_extensions import override as redo


__all__ = ["listed", "Listed"]


def listed(a, /, b, *, c):
    def inner(x, *rest, **more):
        pass

    class Inner:
        def method(self):
            pass


def unlisted(*  args, **  kwargs):
    pass


class Listed:
    def __init__(self):
        pass

    def __init__(self, x: int):
        pass

    def __len__(self):
        pass

    def _hidden(self):
        pass

    def shown(self):
        pass

    @property
    def value(self):
        pass

    @value.setter
    def value(self, value):
        pass

    @value.deleter
    def value(self):
        pass

    @staticmethod
    def static(a):
        pass

    @builtins.classmethod
    def klass(cls, a):
        pass

    class Nested:
        def method(self):
            pass

    class _Secret:
        def method(self):
            pass


class Unlisted:
    def method(self):
        pass


if True:

    def conditional(self):
        pass


@overload
def twice(a: int) -> int: ...
@overload
def twice(a: str) -> str: ...
def twice(a):
    return a


@t.overload
def apart(a: int) -> int: ...
class Between:
    pass
def apart(a):
    return a


class Overloads:
    @typing.overload
    def run(self, a: int) -> int: ...
    def run(self, a):
        return a

    def other(self):
        def run(a):
            pass


def any_top(a: Any, b: Optional, c: Union, d: Annotated) -> typing.Any: ...
def any_nested(a: Optional[Any], b: Union[int, Any], c: int | Any, d: Annotated[Any, 1]): ...
def any_not(a: Optional[Optional], b: list[Any], c: None, d: Union[Optional]): ...
def any_tuple(a: Optional[int, Any], b: Annotated[Annotated[Any, 1], 2], c: t.Union[Any]): ...
def quoted(a: "Any", b: "Optional[Any]", c: "int | Any", d: "'int'", e: "not valid ("): ...
def quoted_nested(a: Optional["Any"], b: Union["int", "("], c: "Union['Any', int]"): ...
def stars(*args: Any, **kwargs: "typing.Any"): ...


@override
def overridden(a: Any) -> Any: ...


class Redone:
    @redo
    def overridden(self, a: Any, b): ...


__all__.append("appended")
__all__.extend(["extended"])
__all__ += ["augmented"] + list(["wrapped"])


def appended():
    pass


def extended():
    pass


def augmented():
    pass


def wrapped():
    pass
