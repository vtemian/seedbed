from app import events, store
from app.events import publish as announce
from app.store import create
from app.db import uninterrupted


async def save(job):
    await store.update(job)
    await events.publish(job)


class Jobs:
    @staticmethod
    async def add(job):
        if job:
            x = [await create(n) for n in job]
        return await (announce(x))


def outer():
    async def inner(job):
        async with job:
            await create(job)
        for n in job:
            await announce(n)

    return inner


@other
async def marked(job):
    import time

    await time.save(job)
    await announce(job)
