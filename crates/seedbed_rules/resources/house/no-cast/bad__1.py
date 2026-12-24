import typing
import typing as t
import typing_extensions
from typing import cast
from typing import cast as narrow
from typing_extensions import cast as other

one = cast(int, "1")
two = narrow(int, "2")
three = other(int, "3")
four = typing.cast(int, "4")
five = t.cast(int, "5")
six = typing_extensions.cast(int, "6")


def load(value: object) -> int:
    return cast(int, value)


class Box:
    held = cast(int, 1)

    @wrapped(cast(int, 2))
    async def load(self) -> list:
        return [(lambda: t.cast(list, []))() for _ in "éé"]
