async def direct():
    yield from range(1)

    def inner():
        yield from range(1)

    class C:
        yield from range(1)

    value = lambda: (yield from range(1))


def sync():
    yield from range(1)


yield from range(1)
