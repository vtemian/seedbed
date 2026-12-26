from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from aiofiles import open

open("f", "r")


def later():
    open("f", "r")
    open = 1


def shadowed():
    open = 1
    open("f", "r")


def annotated():
    open: int
    open("f", "r")
