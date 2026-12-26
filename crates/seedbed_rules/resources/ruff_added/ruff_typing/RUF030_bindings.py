def before(a):
    assert a, print(1)
    print = 1


def after(a):
    print = 1
    assert a, print(1)


assert before, print(1)
del print
assert before, print(2)


def deferred(a):
    assert a, print(1)
