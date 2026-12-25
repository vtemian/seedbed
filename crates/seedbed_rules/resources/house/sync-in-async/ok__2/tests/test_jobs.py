import asyncio
import time

import httpx


async def test_jobs():
    await asyncio.sleep(0)
    httpx.AsyncClient()


def test_sync():
    time.sleep(0)
