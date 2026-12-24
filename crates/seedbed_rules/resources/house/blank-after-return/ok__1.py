def f(x):
    if x:
        return 1

    if x:
        return 2
    # why
    x = 1; return x


def g(x):
    while x:
        raise ValueError
    yield x
    f = lambda: x
    for _ in x:
        return 1

    else:
        pass
