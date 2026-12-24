def a(x):
    return x if isinstance(x, str) else ""


def b(x):
    return [] if not isinstance(x, list) else x


def c(x):
    return x if x and isinstance(x, dict) else {}


def d(x):
    return x if isinstance(x, int) else 0


def e(x):
    return x if isinstance(x, tuple) else ()


def f(x):
    return x if isinstance(x, int) else None
