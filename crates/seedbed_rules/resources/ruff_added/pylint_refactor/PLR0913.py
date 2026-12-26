import builtins
import typing
from typing import overload
from typing_extensions import override


def a(a, b, c, d, e, _f, __):
    pass


def b(a, b, c, d, e, f_):
    pass


def c(a, b, c, /, d, e, f, *g, **h):
    pass


def d(a, b, c, *, d, e, f):
    pass


class C:
    def a(self, a, b, c, d, e):
        pass

    @staticmethod
    def b(a, b, c, d, e, f):
        pass

    @builtins.staticmethod
    def b2(a, b, c, d, e, f):
        pass

    @classmethod
    def c(cls, a, b, c, d, e):
        pass

    def __new__(cls, a, b, c, d, e):
        pass

    @override
    def d(self, a, b, c, d, e, f):
        pass

    @typing.override
    def e(self, a, b, c, d, e, f):
        pass

    @overload
    def f(self, a, b, c, d, e, f):
        pass

    if x:

        def g(self, a, b, c, d, e, f):
            pass

    def h(self):
        def i(a, b, c, d, e, f):
            pass
