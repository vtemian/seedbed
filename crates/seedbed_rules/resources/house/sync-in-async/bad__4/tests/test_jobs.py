import asyncio
import time


async def test_jobs(loop, path):
    time.sleep(0)
    open(path)
    await loop.run_in_executor(None, work)
    await asyncio.to_thread(work)


def test_sync():
    time.sleep(0)
