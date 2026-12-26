import abc
from abc import abstractmethod
from typing import overload
from typing_extensions import override


def f(a, _b, __c__, _, d, *args, **kwargs):
    d = 1


def g(a, b, c):
    a += 1
    del b
    c: int


def stub(a):
    """doc"""


def raising(a):
    raise NotImplementedError


def calling(a):
    raise NotImplementedError("x")


def variable(a):
    msg = "x"
    raise NotImplementedError(msg)


def locals_read(a, b):
    return locals()


def nested(a):
    def inner():
        return locals()


def closure(a, b):
    def inner():
        nonlocal b
        b = 1

    return lambda: a


def handler(a):
    try:
        pass
    except Exception as a:
        pass


@overload
def over(a):
    print()


class C:
    def method(self, a):
        print()

    def no_self(*args):
        print()

    def keyword_only(*, a, b):
        print()

    def __eq__(self, other):
        print()

    def __init__(self, x):
        print()

    def __call__(self, x):
        print()

    def __new__(cls, x):
        print()

    def __init_subclass__(cls, x):
        print()

    def __class_getitem__(cls, x):
        print()

    @staticmethod
    def static(a):
        print()

    @abc.abstractstaticmethod
    def abstract_static(a):
        print()

    @classmethod
    def class_(cls, a):
        print()

    @abstractmethod
    def abstract(self, a):
        print()

    @override
    def overriding(self, a):
        print()

    @property
    def prop(self, a):
        print()


def outer():
    class D:
        def m(self, a):
            print()


x = lambda a, b=1, *c, d, **e: 0
y: "lambda z: 0"


class HoldsClassCell:
    def method(self):
        def create_closure(__class__):
            return (lambda: __class__).__closure__

        return create_closure, lambda __class__: __class__
