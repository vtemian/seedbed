import sys
from typing import NamedTuple

if sys.platform == "win32":

    class Handle(Exception):
        def close(self) -> None:
            self.closed = True

else:

    class Handle(NamedTuple):
        number: int

        def close(self) -> None:
            print(self.number)


class Owned(Handle):
    pass


try:
    from logging import Handler
except ImportError:

    class Handler:
        pass


class Sink(Handler):
    pass


class Point(NamedTuple):
    left: int


class Point(Point):
    def move(self) -> None:
        print(self.left)


Alias = Exception


class Aliased(Alias):
    pass


Stored = models.Model


class Row(Stored):
    pass


IntBox = Box[int]


class Boxed(IntBox):
    pass
