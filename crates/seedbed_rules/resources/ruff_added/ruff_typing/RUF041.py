import typing as t
from typing import Literal, Union

a: "Literal[1, Literal[2]]"
b: Literal[Literal[1], Literal[Literal[2], 3]]
c: Literal[(Literal[1],)]
d: Literal[Literal[()]]
e: Literal[list[Literal[1]]]
f: Literal[1 | Literal[2]]
g: Union[Literal[1], Literal[2]]
h = t.Literal[t.Literal["a"], "b"]
i: list["Literal[Literal[1]]"]
j: Literal["Literal[1]"]
