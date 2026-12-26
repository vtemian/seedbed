import itertools
from itertools import starmap

a = b = ()
starmap(print, zip(a, b))
itertools.starmap(print, zip())
starmap(print, zip(*a))
starmap(print, zip(*a, *b))
starmap(print, zip(*a, b))
starmap(print, zip(a, strict=True))
starmap(print, zip(a, other=True))
starmap(print, zip(a, **b))
starmap(print, (zip(a)),)
starmap(print, map(a, b))
starmap(print, zip(a), 1)
starmap(function=print, iterable=zip(a))
x: "starmap(print, zip(a, b))"


def shadowed(zip):
    starmap(print, zip(a, b))
