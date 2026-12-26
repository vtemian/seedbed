import typing
from typing import cast as convert
from typing_extensions import cast

typing.cast(int, 1)
typing.cast("int", 1)
typing.cast(typ=list[int], val=1)
typing.cast(val=1, typ="x")
convert(int | None, 1)
cast((int, str), 1)
cast(*args)
cast()
x: "typing.cast(int, 1)"
