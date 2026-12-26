import builtins
from builtins import float, frozenset, range, str, tuple


def f(d=tuple([1]), e=str(1), g=range(3), h=frozenset(), i=float("inf")): pass


def g(d=builtins.tuple(), e=int(1)): pass
