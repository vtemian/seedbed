def f(a, *b, **c) -> int:
    return a


def g(x, /, y, *, z): ...


@f
def h(): pass


x = [1, 2][0:1]
y = {1: 2}
z = ...
if (w := x):
    pass
lambda: ...
