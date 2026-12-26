def a(x):
    if x:
        return 1
    import sys

    sys.exit(1)


def b(x, exit):
    if x:
        return 1
    exit(1)


def c(x):
    if x:
        return 1
    later()


def later() -> NoReturn: ...


from typing import NoReturn


def d(x):
    if x:
        return 1
    later()


class K:
    def e(self, x):
        if x:
            return 1
        K.g()

    def f(self, x):
        def inner(y):
            if y:
                return 1
            after()

        return 1

    @staticmethod
    def g() -> NoReturn: ...

    def h(self, x):
        if x:
            return 1
        g()


def after() -> NoReturn: ...


import os
import os.path
import typing as t
from os import abort as stop
from sys import exit as leave


def never() -> t.Never: ...


def i(x):
    import os as o

    if x:
        return 1
    o._exit(1)


def j(x):
    if x:
        return 1
    os.path.sys.exit()


def k(x):
    if x:
        return 1
    stop()


def l(x):
    if x:
        return 1
    leave()


def m(x):
    if x:
        return 1
    never()


class Holder:
    @staticmethod
    def never() -> NoReturn: ...


def n(x):
    if x:
        return 1
    Holder.never()


def o(x):
    if x:
        return 1
    elif x > 1:
        raise ValueError
    else:
        t.assert_never(x)


@staticmethod
def p(x):
    if x:
        return 1


def q(x):
    for _ in x:
        return 1
    else:
        return 2


def r(x):
    while True:
        return 1


def s(x):
    while 1:
        return 1


def u(x):
    assert False, x


def v(x):
    with x:
        if x:
            return 1


async def w(x):
    async with x:
        return 1


def y(x):
    match x:
        case 1:
            return 1
        case _:
            pass


def z(x):
    try:
        return 1
    except ValueError:
        pass


def gen(x):
    if x:
        return 1
    yield


def gen2(x):
    def inner():
        yield

    if x:
        return 1


def defaults(x):
    def inner(a=(yield)):
        pass

    if x:
        return 1


def klass(x):
    class Inner:
        yield

    if x:
        return 1
