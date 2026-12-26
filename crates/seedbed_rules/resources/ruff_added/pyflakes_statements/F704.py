yield
yield 1
yield from x
await x
x = yield
(yield)
[(yield) for x in y]
[x for x in (yield)]
[await x for x in y]
[x for x in await y]
(await x for x in y)
{await x for x in y}
{x: (yield) for x in y}
((yield) for x in y)
lambda: (yield)
lambda x=(yield): x
@(yield)
def decorated(a=(yield), *, b=await c):
    yield
    yield from a


class C((yield)):
    yield 1
    await x
    a = [await x for x in y]
    b = (await x for x in y)


def f():
    class D:
        yield
        await x

    [(yield) for x in y]
    [await x for x in y]
    (await x for x in y)
    lambda: (yield)


async def g():
    yield
    await x
    yield from y
    [await x for x in y]


