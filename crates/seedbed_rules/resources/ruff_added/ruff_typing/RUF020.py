import typing as t
from typing import Never, NoReturn, Union
from typing_extensions import Never as Bottom

a: "Never | int"
b: "Union[int, NoReturn]"
c: Union[Never,]
d: Union[(Never, Never)]
e = Bottom | int
f: t.Union[t.Never, int] | None
g: Union["Never", int]
h: list["int | t.NoReturn"]
