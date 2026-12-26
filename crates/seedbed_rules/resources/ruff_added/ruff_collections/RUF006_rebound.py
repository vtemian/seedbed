import asyncio
from asyncio import create_task


async def awaited_then_rebound():
    task = create_task(first())
    await task
    task = create_task(second())


async def parameter_then_rebound(task):
    await task
    task = create_task(second())


async def never_read():
    task = create_task(first())
    task = create_task(second())


async def read_only_at_the_end():
    task = create_task(first())
    task = create_task(second())
    await task


async def deleted_between():
    task = create_task(first())
    del task
    task = create_task(second())


async def read_then_deleted():
    task = create_task(first())
    await task
    del task
    task = create_task(second())


async def annotated():
    task: asyncio.Task
    task = create_task(first())


async def augmented(tasks):
    tasks += create_task(first())
    other = create_task(first())
    other += 1


async def walrus_after():
    task = create_task(first())
    assert (task := second)


async def walrus_between():
    task = create_task(first())
    (task := second)
    task = create_task(second())
