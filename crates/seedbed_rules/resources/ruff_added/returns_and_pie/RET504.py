import contextlib
from contextlib import suppress


def a():
    x = 1
    return x


def b():
    x: int
    x = 1
    return x


def c():
    nonlocal x
    x = 1
    return x


def d():
    x = 1

    def inner():
        return x

    return x


def e():
    x = 1
    items = [x for _ in range(3)]
    x = 2
    return x


def f():
    x = 1
    items = [x for _ in range(3)]
    return x


def g():
    x = 1
    later = lambda: x
    x = 2
    return x


def h():
    try:
        x = 1
        return x
    finally:
        print(x)


def i():
    try:
        x = 1
        return x
    finally:
        x = 2


def j():
    try:
        x = 1
        return x
    finally:
        del x


def k(p):
    with open(p) as f:
        x = f.read()
    return x


def l(p):
    with contextlib.suppress(OSError):
        x = p.read()
    return x


def m(p):
    with suppress(OSError):
        x = p.read()
    return x


async def n(p):
    async with p:
        x = 1
    return x


def o(p):
    if p:
        x = 1
        return x
    elif p > 1:
        x = 2
        return x
    else:
        x = 3
    return x


def q():
    x = y = 1
    return x


def r():
    x = 1
    return (x)


def s():
    x = 1
    return x
    x = 2


def t():
    class C:
        x = 1

    x = 2
    return x


def u(p):
    match p:
        case 1:
            x = 1
            return x


def v():
    x = 1; return x


def w():
    global x
    x = 1
    return x
