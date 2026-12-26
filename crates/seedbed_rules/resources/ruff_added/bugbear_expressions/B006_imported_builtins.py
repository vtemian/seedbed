import builtins
from builtins import int, list, tuple


def f(b, f: int = [], g: builtins.int = [], h: tuple = [], i=list()): pass


def g(f: int | None = {}, *, e: tuple[int] = {}): pass
