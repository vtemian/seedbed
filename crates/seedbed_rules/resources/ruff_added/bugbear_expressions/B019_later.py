import enum
from functools import cache


class BaseIsDefinedLater(LaterEnum):
    @cache
    def read(self):
        pass


class LaterEnum(enum.Enum):
    pass


class Outer:
    class Kind(enum.Enum):
        pass

    class Sibling(Kind):
        @cache
        def read(self):
            pass


class Rebound(enum.Enum):
    pass


Rebound = object


class OfRebound(Rebound):
    @cache
    def read(self):
        pass


class Plain(enum.Enum):
    pass


class OfPlain(Plain):
    @cache
    def read(self):
        pass


class Nested:
    class Kind(enum.Enum):
        pass


class OfNested(Nested.Kind):
    @cache
    def read(self):
        pass


def inside():
    class OfLast(Last):
        @cache
        def read(self):
            pass


class Last(enum.Enum):
    pass
