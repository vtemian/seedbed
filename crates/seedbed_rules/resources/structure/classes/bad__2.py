import logging
from dataclasses import dataclass
from enum import Enum
from typing import NamedTuple, Protocol


@dataclass(frozen=True)
class Failure(Exception):
    code: int


class Shape(NamedTuple, Protocol):
    side: int


class Loud(logging.Handler, Exception):
    pass


class LouderStill(Loud):
    pass


class Mixin:
    pass


class Mixed(Mixin, Enum):
    ONE = 1


class Unknown(missing.Thing, Exception):
    pass


class First(Second):
    pass


class Second(First):
    pass
