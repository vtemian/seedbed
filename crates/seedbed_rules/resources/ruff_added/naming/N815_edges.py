import collections
from typing import Generic, NamedTuple, TypedDict, TypeVar
import typing as t

T = TypeVar("T")


class Base(t.TypedDict):
    fieldName: int


class Derived(Base):
    otherName: int


class Wrapped(TypedDict, Generic[T]):
    itemName: T


class Plain:
    mixedCase = 1
    _mixedCase: int
    mixed_Case, otherCase = 1, 2
    maxDiff = None
    Upper = 1
    pointType = collections.namedtuple("pointType", [])
    recordType = NamedTuple("recordType", [])
    comprehension = [innerName for innerName in range(1)]
    for loopName in range(1):
        pass
    match value:
        case captureName:
            pass
    type aliasName = int


moduleName = 1
moduleTuple = collections.namedtuple("moduleTuple", [])
[walrusName := 1 for _ in range(1)]
if (otherWalrus := 1):
    pass
match value:
    case [firstName, *restName]:
        pass
    case {**mappingName}:
        pass


def inside():
    global declaredName
    declaredName = 1
    localName = 2
