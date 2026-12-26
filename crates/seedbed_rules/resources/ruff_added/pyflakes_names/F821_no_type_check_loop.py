import typing as t


def g(q):
    return lambda: 1


@t.no_type_check
def f(xs):
    for y in xs:
        print(y)


missing
