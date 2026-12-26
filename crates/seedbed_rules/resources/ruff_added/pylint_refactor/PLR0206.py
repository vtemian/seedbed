import abc
import enum
import functools
import types
from functools import cached_property


class A:
    @property
    def a(*args):
        pass

    @property
    def b(self, **kwargs):
        pass

    @cached_property
    def c(self, x):
        pass

    @functools.cached_property
    def d(self, *, x):
        pass

    @abc.abstractproperty
    def e(self, x):
        pass

    @enum.property
    def f(self, x):
        pass

    @types.DynamicClassAttribute
    def g(self, x):
        pass

    @property()
    async def h(self, x):
        pass

    @a.setter
    def a(self, x):
        pass


@property
def top(a, b):
    pass
