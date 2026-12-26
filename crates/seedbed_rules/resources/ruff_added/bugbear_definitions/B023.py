import functools

for x in range(3):
    def f():
        def g():
            return x
        return g

for x in range(3):
    ok = lambda x: x
    ok2 = lambda x=x: x
    bad = lambda y=x: x
    later = [lambda: x for y in range(2)]
    called = (lambda: x)()
    mapped = map(lambda y: x, [])
    kw = sorted([], key=lambda y: x)
    red = functools.reduce(lambda a, b: x, [])
    other = obj.reduce(lambda a, b: x, [])

    def ret():
        return lambda: x

    @deco(lambda: x)
    def decorated(a=x, b: x = 1) -> x:
        return 1

    def stores():
        x = 1
        return x

    def walrus():
        return (x := 1), x

    safe = lambda: (x for x in range(3))

for a, *b in c:
    d += 1
    e: int = 0
    lambda: (a, b, d, e, f, g)
    with h() as f:
        g = 1

    def inner():
        g = 2

while n:
    n -= 1

    async def body():
        await n

async def m():
    async for q in z:
        lambda: q

[lambda: (i, j) for i in range(3) for j in range(3)]
{i: lambda: i for i in range(3)}
(lambda: i for i in range(3))
def outer():
    return lambda: [lambda: k for k in s]
