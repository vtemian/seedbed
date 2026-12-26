import typing
from typing import TYPE_CHECKING, cast


class C:
    id: int
    print(id)

    try:
        pass
    except Exception as str:
        pass

    for int in ():
        pass

    def f(self, x: id) -> list[int]:
        return int


x: "a" | int | "b" = 1
y: b"a" | int = 1

if 1:
    pass
elif TYPE_CHECKING:
    pass

if 1:
    pass
elif TYPE_CHECKING:
    import os

os
cast(val=1, typ=int)
cast(int for _ in ())
z = list["a" | int]
