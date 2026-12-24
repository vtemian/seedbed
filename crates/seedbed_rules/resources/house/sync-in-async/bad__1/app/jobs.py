import asyncio
import io
import os
import subprocess
import time
from time import sleep as nap

import requests


async def poll(loop, pool, path):
    time.sleep(1)
    nap(1)
    requests.get("https://example.com")
    requests.Session()
    subprocess.run(["ls"])
    subprocess.check_output(["ls"])
    open(path)
    io.open(path)
    await loop.run_in_executor(pool, time.sleep, 1)
    await asyncio.to_thread(os.replace, path, path)
    await asyncio.to_thread(os.remove, path)
    await asyncio.to_thread(lambda: path)


class Store:
    @staticmethod
    async def load(path):
        return [open(name).read() for name in path]


def outer():
    async def inner():
        match 1:
            case _:
                time.sleep(2)

    return inner


async def shell():
    class Local:
        value = time.sleep(0)

    return Local


def threaded(path):
    return asyncio.to_thread(path.read_text)


def bridged(run_in_threadpool):
    return run_in_threadpool(print)
