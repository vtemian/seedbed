def f(a: Sequence[int] = []):
    pass


def g(a: Sequence[int] = foo()):
    pass


def h(a=attrgetter("x"), b=Later("x")):
    pass


k = lambda a=attrgetter("x"): a

from typing import Sequence
from operator import attrgetter


def outer():
    def inner(a=methodcaller("x")):
        pass

    from operator import methodcaller


class C:
    def m(self, a=date()):
        pass

    from datetime import date


import datetime
import typing
from typing import NewType

Identifier = NewType("Identifier", int)
Plain = NewType("Plain", list)


def shadowed(list, a=list()):
    pass


def calls(
    a=Identifier(1),
    b=Plain([]),
    c=datetime.date.today(),
    d=datetime.date(2000, 1, 1),
    e=list[int](),
    f=frozenset[int](),
    g=lambda: time(),
    h=[lambda x=time(): x],
    i: typing.Union[int, str] = time(),
    j: typing.Annotated[int, "x"] = time(),
    k: "int" = time(),
    l: int | None = time(),
    m: list | None = time(),
    *args,
    n=a.b.c(d()),
):
    pass


quoted: "lambda a=time(): a"
quoted_allowed: "lambda a=list(), b=attrgetter('x'), c=datetime.date(): a"
