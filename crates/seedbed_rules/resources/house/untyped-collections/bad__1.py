import builtins
import typing
import typing as t
from typing import Dict, List
from typing import Dict as Table


def one(a: dict, b: list) -> None:
    pass


def two() -> dict:
    return {}


async def three(*args: list, **kwargs: dict) -> list:
    return []


class Box:
    def four(self, /, a: typing.Dict, *, b: t.List) -> builtins.dict:
        return {}


@cached
def five(a: Dict, b: List, c: Table) -> "dict":
    return a


def six(a: """list""") -> None:
    pass
