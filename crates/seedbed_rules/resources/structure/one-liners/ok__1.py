import functools


@functools.cache
def decorated():
    return 1


def __getattr__(name):
    return name


class Box:
    def __len__(self):
        return 0


def nothing():
    pass


def later() -> int: ...


def documented():
    """Only a docstring."""


def number():
    42


def abstract():
    raise NotImplementedError


def abstract_with_reason():
    raise NotImplementedError("later")


def described():
    """A docstring and a statement."""
    return 1


def two():
    value = 1
    return value


def looping(items):
    for item in items:
        print(item)


def waiting(queue):
    while queue:
        queue.pop()


def choosing(value):
    if value:
        print(value)


def guarded():
    try:
        print()
    except ValueError:
        pass


def grouped():
    try:
        print()
    except* ValueError:
        pass


def managed(lock):
    with lock:
        print()


def matching(value):
    match value:
        case 1:
            print()


async def streaming(source):
    async for item in source:
        print(item)


async def entering(lock):
    async with lock:
        print()


def defining():
    def inner():
        pass


def classing():
    class Inner:
        pass
