import typing as t
from typing import Protocol


class Reader(Protocol):
    def read(self, size: int, /, *places, whence=0, **extra) -> int: ...

    async def seek(self, offset):
        """Move."""
        ...

    def close(self, force):
        pass

    def open(self, mode):
        raise NotImplementedError

    async def shut(self, hard):
        """Shut."""
        raise NotImplementedError("shut")


@t.overload
def load(path: int): ...


@t.overload
def load(path: str): ...


def load(*given):
    return given


print(Reader.read, Reader.seek, Reader.close, Reader.open, Reader.shut, load)
