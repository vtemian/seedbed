def a(x, _y, z_):
    for x in z:
        pass
    for x in z:
        pass
    for _y in z:
        pass
    for z_ in z:
        pass


def b(x):
    x = 1
    for x in y:
        pass


def c(x):
    with y as x:
        pass
    try:
        pass
    except E as x:
        pass


def d(x):
    def e():
        for x in y:
            pass

    class F:
        for x in y:
            pass

    g = lambda: [x for x in y]


def h(x):
    [x for x in y]
    print(x := 1)


def i(x):
    def j():
        nonlocal x
        for x in y:
            pass


def k(*args, **kwargs):
    for args in y:
        with z as (kwargs, other):
            pass


x = 1


def m():
    for x in y:
        pass


def n(y):
    def o():
        for y in z:
            pass

    y = 2


async def p(x):
    async for x in y:
        pass
    match y:
        case x:
            pass


def q(x):
    del x
    for x in y:
        pass


def r(x):
    x: int
    for x in y:
        pass


def s(x):
    global_name = 1

    def t(x):
        for x in y:
            pass


class U:
    def v(self):
        for self in y:
            pass
