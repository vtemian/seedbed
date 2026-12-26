from enum import Enum
from typing import cast

class A(Enum):
    X = ...
    Y = ...
    Z = cast(int, ...)
    W = cast(int, ...)
    A = 1
    B = 1
