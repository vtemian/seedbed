import contextvars

v = contextvars.ContextVar("v", default=list())
w = contextvars.ContextVar("w", default=int())


def before(a=deque(), b: Seq = [], c=Fraction()):
    pass


def first(a=list(), b=set(), c=dict()):
    pass


def numbers(a=int(), b=str(), c=float(), d=bytes()):
    pass


def annotated(a: int = foo(), b: str = []):
    pass


x = lambda a=bool(): 1


def outer():
    def inner(a=tuple(), b=frozenset()):
        pass

    tuple = 1


class Holder:
    range = 3

    def before(self, a=range()):
        pass


class Later:
    def method(self, a=slice()):
        pass

    slice = 3


def list():
    pass


def int():
    pass


class str:
    pass


str = 2
dict = 2
from x import bytes, float, set
from collections import deque
from fractions import Fraction
from typing import Sequence as Seq


def bool():
    pass


def frozenset():
    pass
