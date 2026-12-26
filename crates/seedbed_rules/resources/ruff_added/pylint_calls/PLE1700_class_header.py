async def f():
    class C((yield from x)):
        pass


async def g():
    @(yield from x)
    class D:
        pass


async def h():
    class E:
        y = yield from x
