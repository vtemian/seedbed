import app.db
from app import db, events, store
from app.db import uninterrupted
from app.db import uninterrupted as whole


@uninterrupted
async def plain(job):
    await store.update(job)
    await events.publish(job)


@db.uninterrupted
async def dotted(job):
    await store.update(job)
    await events.publish(job)


@whole
async def aliased(job):
    await store.update(job)
    await events.publish(job)


async def only_saves(job):
    await store.update(job)
    await store.create(job)


async def not_awaited(job):
    events.publish(job)
    await store.update(job)
    gather(store.create(job))


async def split(job):
    async def first():
        await store.update(job)

    class Later:
        async def second(self):
            await events.publish(job)

    later = lambda: events.publish(job)
    await store.update(job)


async def other(store, events, job):
    await store.update(job)
    await events.publish(job)
    await job.update()
    await job.publish()
