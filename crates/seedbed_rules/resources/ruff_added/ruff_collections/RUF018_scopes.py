def used_after():
    assert (a := 1)
    return a


def only_inside():
    assert (b := 1)
    assert b


def rebound():
    assert (c := 1)
    c = 2
    return c


def closure():
    assert (d := 1)

    def inner():
        return d


def comprehension():
    assert any((e := i) for i in range(3))
    return e


def deleted():
    assert (f := 1)
    del f


assert (g := 1)
__all__ = ["g"]
assert (h := 1)
h
