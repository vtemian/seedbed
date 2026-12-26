import functools
from enum import property as eproperty


def a(x):
    if x:
        return
    return None


class B:
    @property
    def p(self):
        return None

    @functools.cached_property
    def q(self):
        return None

    @eproperty
    def r(self):
        return None

    @property.setter
    def s(self, value):
        return None


def c() -> None:
    return None


def d() -> "None":
    return None


def e() -> int | None:
    return None


def f(x):
    if x:
        return 1
    return None


def g():
    return None


def h(x):
    x()
    return (None)
