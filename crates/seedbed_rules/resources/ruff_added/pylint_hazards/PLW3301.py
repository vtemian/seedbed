import builtins
from builtins import max as biggest

a = [1]
min(*a, min(1, 2))
min(1, min())
min(1, builtins.min(2, 3))
biggest(1, max(2, 3))
max(1, biggest(2, 3))
min(1, *min(a))
min(1, min(2, 3), **a)
x: "min(1, min(2, 3))"


def shadowed(min):
    min(1, min(2, 3))


from os import *

max(1, max(2, 3))
