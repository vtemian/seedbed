from typing import Protocol, overload


class Reader(Protocol):
    def read(self, size):
        return 1

    def seek(self, make=lambda place: 1): ...


class File(Reader):
    def read(self, limit): ...


def stub(argument): ...


@overload
def load(path: int): ...


@overload
def load(path: str): ...


def load(path): ...


@overload
def later(first):
    def inner(second): ...

    return inner


print(Reader.read, Reader.seek, File, stub, load, later)


class Raiser(Protocol):
    def fail(self, reason):
        raise ValueError

    def leave(self, code):
        print(1)
        raise NotImplementedError


print(Raiser.fail, Raiser.leave)
