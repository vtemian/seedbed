def a(x):
    return str(x or "")


def b(x, y):
    return int(x or y or 1), float(x or None)


def c(x):
    return int(x or "7", base=10)
