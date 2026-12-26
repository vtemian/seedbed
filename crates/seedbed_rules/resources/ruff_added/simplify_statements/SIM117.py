with a:
    with b:
        with c:
            pass

with a:
    with b:
        with asyncio.timeout(1):
            pass

async def f():
    async with a:
        with b:
            pass

with a:
    pass
    with b:
        pass

if x:
    with a:
        with b:
            pass
