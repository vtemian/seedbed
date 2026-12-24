import asyncio
import subprocess
import time

import httpx


def sleeper(path):
    time.sleep(1)
    subprocess.run(["ls"])
    return open(path)


async def nap(path, handle=open("/dev/null")):
    def blocking():
        time.sleep(1)
        return open(path)

    await asyncio.sleep(1)
    async with httpx.AsyncClient() as client:
        await client.get("https://example.com")

    return blocking, lambda: time.sleep(1)


async def shadowed(open, requests):
    open("x")
    requests.get("y")
