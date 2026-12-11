import os
from os import path as p
global g
x = None if True else False


async def f():
    await f()
    async with x as y:
        pass
    async for i in x:
        pass


def g(a):
    nonlocal_value = 1
    assert a is not None and a or not a
    del a
    for i in x:
        if i:
            break
        elif i in x:
            continue
        else:
            pass
    while True:
        try:
            raise
        except E:
            pass
        finally:
            pass
        return lambda: 1
    with x:
        yield 1


def h():
    v = 1

    def i():
        nonlocal v
        v = 2


class C:
    pass
