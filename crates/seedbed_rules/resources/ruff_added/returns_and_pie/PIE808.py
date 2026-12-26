import builtins
from builtins import range as r

range(0, 10)
range(0x0, 10)
range(0.0, 10)
range(False, 10)
range(-0, 10)
range(0, *x)
range(0, 10, 1)
range(0, stop=10)
builtins.range(0, 1)
r(0, 1)
x: "range(0, 1)"


def f(range):
    range(0, 1)
