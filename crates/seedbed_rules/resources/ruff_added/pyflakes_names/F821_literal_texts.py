import random
from typing import List, Literal, cast

a: Literal[list["no"], cast("no", 1)] = 1
b: List[Literal[list["no"], random.random()]] = 1
c = Literal[random.random(), list[random.random()], list["no"]]
d: "Literal[list['no'], cast('no', 1)]" = 1


def unknown():
    e: Literal["no"] = 1
    f: "Literal['no']" = 1
    return e, f
