import asyncio
import time

from fastapi.testclient import TestClient


async def test_jobs(loop, path):
    TestClient(loop)
    time.sleep(0)
    open(path)
    await loop.run_in_executor(None, work)
    await asyncio.to_thread(work)


def test_sync():
    time.sleep(0)
