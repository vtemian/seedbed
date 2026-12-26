def a():
    x()
    return None


def b() -> None:
    x()
    return


def c() -> int:
    x()
    return


def d():
    """doc"""
    return


def e():
    b"doc"
    return


def f():
    f"doc"
    return


def g():
    return


def h():
    def inner():
        return 1

    return


def i():
    if x:
        return

    return


def j():
    class C:
        def k(self):
            return

    return


async def k():
    await x
    return
