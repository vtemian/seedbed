import asyncio
from asyncio import create_task, ensure_future


def declared():
    global shared
    shared = asyncio.create_task(work())


def enclosing():
    value = None

    def inner():
        nonlocal value
        value = asyncio.create_task(work())

    return inner


def rebound():
    task = create_task(work())
    task = create_task(work())


def used_later():
    task = create_task(work())
    task = create_task(work())
    return task


def deleted():
    task = ensure_future(work())
    del task


def closure():
    task = create_task(work())

    def inner():
        return task


def walrus():
    if task := create_task(work()):
        pass


def augmented():
    task = create_task(work())
    task += 1


def loop_method():
    loop = asyncio.get_running_loop()
    loop.create_task(work())
    other = asyncio.new_event_loop()
    kept = other.create_task(work())


def annotated():
    task: asyncio.Task = create_task(work())


class Holder:
    task = create_task(work())


exported = create_task(work())
__all__ = ["exported"]
module_level = create_task(work())
x: "create_task(work())"
[create_task(work())]
