import pathlib, contextlib, tempfile
from pathlib import Path

Path("a").open()
pathlib.Path("a").open().close()
x = open("a").read()
with contextlib.ExitStack() as stack:
    f = stack.enter_context(open("a"))
g = stack.enter_context(open("a"))
with a:
    h = open("a")
with open("a") as i, b(open("c")):
    pass


def __enter__(self):
    return_value = open("a")


class C:
    def __enter__(self):
        self.f = open("a")


class Reader:
    pass


def open_reader():
    handle = input()


def input():
    pass
