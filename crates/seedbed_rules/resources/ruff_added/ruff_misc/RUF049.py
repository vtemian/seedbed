import dataclasses
import enum
from dataclasses import dataclass
from enum import Enum

import attr


class Base(Enum):
    pass


@dataclass(frozen=True)
class Inherited(Base):
    A = 1


@dataclasses.dataclass
class Outer(enum.IntFlag):
    A = 1


class Holder:
    class Kind(Enum):
        pass


@dataclass
class Nested(Holder.Kind):
    pass


@attr.s
@dataclass
class AttrsFirst(Enum):
    pass


@dataclass
@attr.s
class StdlibFirst(Enum):
    pass


@dataclass
class Plain(object):
    pass


@dataclass
class Later(Defined):
    pass


class Defined(Enum):
    pass


def local():
    @dataclass
    class Inner(After):
        pass


class After(Enum):
    pass
