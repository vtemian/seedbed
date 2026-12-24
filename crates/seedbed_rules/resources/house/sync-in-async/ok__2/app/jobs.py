import asyncio
import os


async def move(path):
    await asyncio.to_thread(os.replace, path, path)
