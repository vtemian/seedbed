def a(x):
    if x:
        return 1
    elif x > 1:
        return 2
    else:
        return 3


def b(x):
    if x:
        print(x)
    elif x > 1:
        return 2
    else:
        return 3


def c(x):
    if x:
        for _ in x:
            if x:
                return 1
            else:
                pass
    else:
        return 2


def d(x):
    if x:
        raise ValueError
        return 1
    else:
        return 3


class E:
    if True:
        return 1
    else:
        pass


def f(x):
    class Inner:
        if x:
            return 1
        else:
            pass

    return 2


def g(x):
    yield
    if x:
        return 1
    else:
        return 2


def h(x):
    if x:
        return 1
    # comment
    else:  # else comment
        return 2


def i(x):
    return x


def j(x):
    if x: return 1
    else: return 2


def k(x):
    with x:
        if x:
            return 1
        else:
            return 2
