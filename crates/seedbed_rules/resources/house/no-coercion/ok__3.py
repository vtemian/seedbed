def a(x):
    return x if isinstance(x, str) else "none"


def b(x):
    return "" if isinstance(x, str) else x


def c(x, isinstance):
    return x if isinstance(x, str) else ""


def d(x):
    return x if x is None else ""


def e(x):
    if isinstance(x, str):
        return x
    return ""
