import typing as t
from typing import Any
from typing import Any as Everything


def one(value: Any) -> None:
    pass


def two(value: t.Any) -> "Any":
    return value


def three(first: Any, second: Any) -> Any:
    return first


LOOSE = Any


class Shape:
    field: typing.Any


async def four(*args: Any, **kwargs: Any) -> None:
    held = lambda: Any
