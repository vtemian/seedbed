import typing
from typing import TypeVar, cast


class Given:
    pass


class Bound:
    pass


class Quoted:
    pass


def convert(cast, value):
    return cast("Given", value)


def build(TypeVar):
    return TypeVar("T", bound="Bound")


def apply(typing):
    return typing.cast("Quoted", 1)


print(convert, build, apply, typing, TypeVar, cast)
