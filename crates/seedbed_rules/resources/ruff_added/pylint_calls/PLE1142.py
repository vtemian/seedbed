import asyncio


def sync():
    await asyncio.sleep(1)
    async with a as b:
        pass
    async for c in d:
        pass
    [x async for x in y]
    {x async for x in y}
    {x: 1 async for x in y}
    [await x for x in y]
    (await x for x in y)
    (x async for x in y)
    (x for x in await y)
    [(await x for x in z) for z in w]
    (await x for x in [await y async for y in z])
    lambda: (await z)


async def fine():
    await asyncio.sleep(1)
    [x async for x in y]
    lambda: await z

    class C:
        await asyncio.sleep(1)

    def inner(a=await b):
        await c


@(await decorator)
async def outer(a=await b):
    pass


await asyncio.sleep(1)
value: "await x" = 1


class Top:
    await asyncio.sleep(1)
