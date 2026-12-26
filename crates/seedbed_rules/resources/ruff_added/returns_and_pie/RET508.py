def a(x):
    if x:
        raise ValueError
    elif x > 1:
        raise TypeError
    else:
        return 3


def b(x):
    for _ in x:
        if x:
            continue
        else:
            raise ValueError


def c(x):
    while x:
        if x:
            break
        elif x:
            continue
        else:
            break
