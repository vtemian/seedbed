import typing as t
from typing import TypeVar, cast


class Row:
    pass


class Upper:
    pass


class Item:
    pass


class Element:
    pass


class Inner:
    pass


class Field:
    pass


class Aliased:
    pass


class Base[T]:
    pass


class Rows(Base["Element"]):
    pass


def read(value) -> "list[Item]":
    field: "dict[str, 'Inner']" = value
    return cast("Row", field)


Kind = TypeVar("Kind", bound="Upper")
type Name = "Aliased"

print(read, Kind, Rows, Name, t.cast(list["Field"], 1))
