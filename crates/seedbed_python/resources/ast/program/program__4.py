import asyncio


async def fetch(session, url, *, timeout=10):
    async with session.get(url, timeout=timeout) as response:
        data = await response.read()
    return data


async def gather(items):
    results = []
    async for item in items:
        results.append(await process(item))
    async with lock, other as handle:
        results.append(handle)
    return results


async def generator(n):
    for i in range(n):
        yield i
        await asyncio.sleep(0)


def sync_generator(n):
    total = yield
    while n:
        received = yield n
        n -= 1
        yield from range(n)
    return total


class Service:
    async def run(self):
        await self.step()

    @staticmethod
    async def step():
        return None
