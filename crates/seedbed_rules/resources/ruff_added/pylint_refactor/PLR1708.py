import builtins


def a():
    yield
    raise builtins.StopIteration()


def b():
    x = yield from y
    raise StopIteration


def c():
    def inner():
        yield

    raise StopIteration


def d():
    yield

    class C:
        raise StopIteration


def e():
    f = lambda: (yield)
    raise StopIteration


def f():
    @(yield)
    def g():
        pass

    raise StopIteration


def g():
    try:
        yield
    except ValueError:
        raise StopIteration from None


def h(x=(yield)):
    raise StopIteration


async def i():
    yield
    raise StopIteration.value
