import math
from math import ceil

int(round(1.5))
int(round(1.5, None))
int(round(1.5, 0))
int(round(1, 0))
int(round(1, ndigits=-1))
int(round(number=1.5))
int(round(ndigits=1))
int(round(1.5, **{}))
int(round(*[1.5]))
int((round(
    1.5)))
int(ceil(1))
int(math.floor(x))
int(len([]).real)
int(1 if a else 2)
int(1 if a else True)
int(True)
int(-True)
int(~True)
int(not 1)
int(1 + True)
int(True + True)
int(1 / 2)
int(1 ** -1)
int(1 & 2.0)
int(1 and 2)
int(1 or "a")
int((x := 1))
int(1 @ 2)
int(1 < 2)
x: "int(len(a))"
x: "list[int(1)]"

a: int = 1
b = 2
int(round(a, 1))
int(round(b, b))


def function(c: int, *d: int, e: "int" = 1) -> int:
    f, g = 1, 2.5
    with open("x") as h:
        int(round(c, 1))
        int(round(d, 1))
        int(round(e, 1))
        int(round(f, 1))
        int(round(g, 1))
        int(round(function, 1))
        int(round(h, 1))
    if (i := 3):
        int(round(i, 1))
    for j in range(3):
        int(round(j, 1))
    k = 1
    k = 2
    int(round(k, 1))
    l = int(x)
    int(round(l, 1))
    m: int
    int(round(m, 1))
    n = m = 1
    int(round(n, 1))
    int(round(o, 1))
    o = 1
    global p
    int(round(p, 1))


p = 1
