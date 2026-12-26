import abc
import typing
from typing import TYPE_CHECKING, Protocol


class A(Protocol):
    def f(self):
        """Doc."""
        ...

    def g(self):
        """Doc."""
        pass


class B(typing.Protocol[int]):
    """Doc."""

    ...


class C:
    @abc.abstractmethod
    def f(self):
        """Doc."""
        ...

    def g(self):
        """Doc."""
        ...


if TYPE_CHECKING:
    x = 1
    ...
    pass
else:
    x = 2
    ...


if typing.TYPE_CHECKING:
    def f():
        x = 1
        ...
elif TYPE_CHECKING:
    x = 3
    ...

try:
    pass
    x = 1
except ValueError:
    x = 1
    pass
else:
    x = 1
    ...
finally:
    pass
    x = 1

match x:
    case 1:
        x = 1
        ...

pass
