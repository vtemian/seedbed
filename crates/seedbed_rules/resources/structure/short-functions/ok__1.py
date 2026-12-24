from abc import abstractmethod
from functools import cache, cached_property, lru_cache, singledispatch
from functools import lru_cache as memo
from typing import overload

from pytest import fixture


@property
def first():
    return 1


@cached_property
def second():
    return 2


@abstractmethod
def third():
    return 3


@cache
def fourth():
    return 4


@lru_cache(maxsize=1)
def fifth():
    return 5


@singledispatch
def sixth(value):
    return value


@sixth.register
def seventh(value: int):
    return value


@fixture(scope="module")
def eighth():
    return 8


@overload
def ninth(value):
    return value


@memo
def tenth():
    return 10


first(), second(), third(), fourth(), fifth()
sixth(6), seventh(7), eighth(), ninth(9), tenth()
