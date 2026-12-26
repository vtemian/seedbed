import random
from typing import *

x: Literal["A1"] = 1
y: "Literal['A2']" = 1
z: list[Annotated["A3", random.random()]] = 1
cast("no", 1)
TypeVar("T", bound="no")
List["no"]
list["A4"]
