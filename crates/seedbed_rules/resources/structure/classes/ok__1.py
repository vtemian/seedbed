import argparse
import dataclasses
import enum
import json
import logging as log
import subprocess
from dataclasses import dataclass as record
from enum import Enum
from http.server import BaseHTTPRequestHandler
from typing import Generic, NamedTuple, Protocol, TypedDict, TypeVar
from unittest import TestCase

import typing_extensions
from pydantic.dataclasses import dataclass as checked
from pydantic_settings import BaseSettings
from sqlalchemy.orm import DeclarativeBase, MappedAsDataclass
from sqlmodel import SQLModel

T = TypeVar("T")


@record
class Order:
    "An order."
    total: int = 0
    first, second = 1, 2
    names = ["a"]
    size = len(names)
    lines: list[str] = dataclasses.field(default_factory=lambda: [])
    ...
    None
    b"raw"
    1.5
    pass

    class Kind(Enum):
        SMALL = 1


@dataclasses.dataclass(slots=True)
class Page(Generic[T]):
    items: list[T]


@checked
class Checked:
    total: int


class Return(Order):
    reason: str


class Colour(str, Enum):
    RED = "red"


class Mode(int, enum.Flag, object):
    READ = 1


class Row(TypedDict, total=False):
    name: str


class Pair(NamedTuple):
    left: int


class Settings(BaseSettings):
    debug: bool = False


class Base(MappedAsDataclass, DeclarativeBase):
    pass


class Hero(SQLModel, table=True):
    name: str


class Late(typing_extensions.TypedDict):
    name: str


class Reader(Protocol[T]):
    name: str

    @property
    def size(self) -> int: ...

    def read(self) -> T:
        "Read."

    def close(self) -> None:
        "Close."
        pass

    async def wait(self) -> None:
        raise NotImplementedError("wait")

    def stop(self) -> None:
        raise NotImplementedError


class OrderError(Exception):
    def __init__(self, order: Order) -> None:
        super().__init__(order.total)


class Lost(OrderError, KeyError):
    def tell(self) -> str:
        return "lost"


class Failed(subprocess.CalledProcessError):
    pass


class Sink(log.Handler):
    def emit(self, line: log.LogRecord) -> None:
        print(line)


class Store(argparse.Action):
    def __call__(self) -> None:
        print(self)


class Encoder(json.JSONEncoder):
    def default(self, value: Order) -> int:
        return value.total


class Site(BaseHTTPRequestHandler):
    def do_GET(self) -> None:
        self.send_response(200)


class OrderTest(TestCase):
    def test_total(self) -> None:
        class Local(Exception):
            def tell(self) -> str:
                return "local"

        self.assertRaises(Local)
