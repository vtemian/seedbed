async with a as b, a.c() as d:
    async for x in b:
        try:
            await x
        except Exception:
            pass
with (open("a") as f, open("b") as g):
    while f:
        for z in g:
            with z:
                z.close()
