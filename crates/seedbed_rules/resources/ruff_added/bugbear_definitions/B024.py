import abc
import typing
from abc import ABC, ABCMeta, abstractmethod


class A(ABC):
    @typing.overload
    def f(self): ...

    @abc.abstractproperty
    def g(self):
        pass


class B(metaclass=ABCMeta):
    @property
    async def f(self):
        """doc"""
        ...

    def g(self):
        return 1

    def h(self):
        "a" "b"

    def i(self):
        b"x"

    def j(self):
        f"x"


class C(ABC):
    x: int


class D(ABC, object):
    def f(self):
        pass


class E(metaclass=abc.ABCMeta, x=1):
    pass


class F(abc.ABC):
    pass
