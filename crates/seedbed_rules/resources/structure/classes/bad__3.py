import builtins as native
import dataclasses as dc
from enum import StrEnum
from typing import TypedDict

from pydantic import BaseModel as Schema
from pydantic import field_validator


@dc.dataclass
class Order:
    total: int = 0

    @property
    def paid(self) -> bool:
        return self.total == 0

    async def send(self) -> None:
        pass

    @staticmethod
    def empty() -> None: ...


class Colour(StrEnum):
    RED = "red"

    def label(self) -> str:
        return self.title()


class Payload(Schema):
    name: str

    @field_validator("name")
    @classmethod
    def check_name(cls, value: str) -> str:
        return value


class Wide(Payload):
    if native:
        extra: str

    for step in range(3):
        pass

    print("loaded")
    f"{step}"
    step += 1
    del step
    type Name = str


class Assigned(TypedDict):
    shout = lambda self: self
    typed: object = lambda self: self
    made = classmethod(print)
    fixed = native.staticmethod(print)
    area = property(fget=print)
