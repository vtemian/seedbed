from typing import no_type_check


@no_type_check
def f(xs):
    return sorted(xs, key=lambda x: x)


def g(a: Foo): return Bar


Baz
