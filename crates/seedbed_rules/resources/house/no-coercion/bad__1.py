import typing as t
from typing import Any


def one(value: object, other: int) -> None:
    pass


async def two(a: int | Any, /, *args: object, **kwargs: t.Any) -> None:
    pass


class Box:
    def take(self, *, item: "str | None | Any") -> None:
        def inner(x: "object"):
            pass
