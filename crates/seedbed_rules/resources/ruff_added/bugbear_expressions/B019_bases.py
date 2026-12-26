import enum
import functools
from dataclasses import dataclass


class Holder:
    class Base(enum.Enum):
        pass


class Local(enum.Enum):
    pass


def outer():
    class Colour(Local):
        @functools.cache
        def method(self):
            pass

    @dataclass
    class Shade(Holder.Base):
        pass

    Local = 1
    Holder = 1


class Rebound(Local):
    @functools.cache
    def method(self):
        pass


Local = 1


class Plain(Local):
    @functools.cache
    def method(self):
        pass


enum = 1
