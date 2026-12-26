def pair():
    return 1, 2


def reads_before():
    print(x)
    x, y = pair()


def read_in_value():
    a, b = b, 1


def closure():
    seen, unseen = pair()

    def inner():
        return seen


def deleted():
    a, b = pair()
    print(a)
    del a, b
    a, b = pair()


def shadowed():
    a, b = pair()
    a, b = pair()
    return a


def augmented():
    total, rest = pair()
    total += 1


def local_scope():
    a, b = pair()
    return locals()


def comprehension_locals():
    a, b = pair()
    return [locals() for _ in a]


def lambda_scope():
    return lambda: locals()


def declared():
    global module_name
    module_name, other = pair()


def outer():
    kept, dropped = pair()

    def inner():
        nonlocal kept
        kept, extra = pair()


def literals():
    a, b = 1, 2
    (c, d) = e = 1, 2
    (f, g) = (h, i) = 1, 2
    j = k, m = pair()
    [n, *o] = pair()
    p, (q, _r) = pair()
    s = t = 1
    with open("f") as (u, v):
        pass
    with open("f") as [w, z]:
        pass
    for aa, bb in pair():
        pass
    cc: int = 1
    dd, ee = (ff := 1), pair()
    gg, hh = [ii := pair(), 1]


def annotated():
    a, b = pair()
    a: int


def keyed():
    values = {}
    values["a"], __, _1, _a_, __tracebackhide__ = pair()


class Body:
    a, b = 1, 2
    c, d = pair()


first, second = pair()
