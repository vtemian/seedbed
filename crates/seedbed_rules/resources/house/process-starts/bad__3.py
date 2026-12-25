import asyncio
from asyncio import create_subprocess_exec

async def go():
    await asyncio.create_subprocess_shell("ls")
    await create_subprocess_exec("ls")
    await asyncio.gather(create_subprocess_exec)
