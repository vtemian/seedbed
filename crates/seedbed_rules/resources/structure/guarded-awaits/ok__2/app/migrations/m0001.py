from events import publish
from store import update


async def pair(job):
    await update(job)
    await publish(job)
