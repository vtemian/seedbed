assert (a,)
assert (), "empty"
assert (a, b), "two"
assert ((a, b))
assert [a]
assert a, (b, c)
if a:
    assert x, y
def f():
    assert (
        x,
        y,
    )
