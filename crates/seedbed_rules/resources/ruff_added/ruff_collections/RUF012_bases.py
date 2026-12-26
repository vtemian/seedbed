import ctypes
import typing
from typing import ClassVar, Final, Sequence
import pydantic
import msgspec
from sqlmodel import SQLModel


class Base(pydantic.BaseModel):
    pass


class Child(Base):
    a: list = []
    b = []


class Generic(Base[int]):
    a: list = []


class Structured(ctypes.Structure):
    _fields_ = []
    other = []


class NotStructured:
    _fields_ = []


class Kinds:
    __slots__ = []
    a: list = []
    b: ClassVar = []
    b = []
    c: ClassVar[list] = []
    d: Final = []
    e: Sequence[int] = []
    f = g = []
    __annotations__ = h = []
    i: "list[int]" = []
    j: list = list()
    k = {}
    m: "ClassVar[list]" = []
    n: typing.Annotated[list, ""] = []
    o = ()


class M(msgspec.Struct):
    a: list = []


class S(SQLModel):
    a: list = []


def inside():
    class Model(pydantic.BaseModel):
        pass

    class Leaf(Model):
        a: list = []

    class Base(ctypes.Structure):
        _fields_ = []

    class Mid(Base):
        _fields_ = []
