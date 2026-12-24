import typing
from typing import Annotated, TypeAlias, TypeAliasType, TypeVar, cast as narrow
from typing import ForwardRef, NewType
from pydantic import TypeAdapter


def one(value: "Any") -> None:
    pass


def two(value) -> "list[Any]":
    return value


held: "int | typing.Any" = 1
nested: "list['Any']" = []
twice: "Optional[\"'Any'\"]" = None
inside: list["Any"] = []
lookup = table["Any"]
Loose: TypeAlias = "Any"
type Other = "Any"
narrow("Any", held)
typing.cast("dict[str, Any]", held)
ForwardRef("Any")
TypeAdapter("list[Any]")
T = TypeVar("T", bound="Any")
U = TypeVar("U", "int", "Any")
Id = NewType("Id", "Any")
Pair = TypeAliasType("Pair", "tuple[Any, Any]")
Solo = TypeAliasType("Solo", value="Any")
marked: Annotated["Any", "x"] = 1
escaped: "\x41ny" = 1
spread: """
    int
    | Any
""" = 1
