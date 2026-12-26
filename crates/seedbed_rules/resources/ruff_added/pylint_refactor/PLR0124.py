import builtins
from typing import Literal

x = 1
x == x
x in x
builtins.len(x) == len(x)
id(x) is id(x)
foo(x) == foo(x)
len(x, y) == len(x, y)
len(x=x) == len(x=x)
x < x < x
C = 1
C == 𝒞
value: "x == x"
a: Literal["len(x) == len(x)"]


def shadowed(len):
    return len(x) == len(x)
