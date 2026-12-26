import module
value = 1


def reassigned():
    try:
        pass
    except A as e:
        pass
    e = None
    return e


def twice():
    try:
        pass
    except A as e:
        pass
    try:
        pass
    except B as e:
        e


def parameter(e):
    try:
        pass
    except A as e:
        pass
    return e


def before():
    e = 1
    print(e)
    try:
        pass
    except A as e:
        pass


try:
    pass
except A as module:
    pass
try:
    pass
except A as value:
    pass
print(module, value)


class Held:
    def lambdas(self):
        lambda: (e := 1)


def plain():
    lambda: (e := 1)


def nonlocal_use():
    counter = 1
    unread = 1

    def inner():
        nonlocal counter
        counter = 2

    inner()


def names_locals():
    kept = 1
    return locals


def calls_locals():
    kept = 1
    return locals()


def dummies():
    _ = 1
    __ = 1
    _é = 1
    _a_ = 1
    _1 = 1
    _é_ = 1


try:
    pass
except E as set:
    pass
set([1])
try:
    pass
except list([1]) as list:
    pass
