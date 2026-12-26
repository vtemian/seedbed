from typing import no_type_check as unchecked


def g(q):
    return [1 for x in q]


@unchecked
def f(xs):
    return sorted(xs, key=lambda x: x)


missing
