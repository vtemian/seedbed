import typing
from typing import cast


def f(x):
    raise ValueError("")
    raise ValueError(b"bytes")
    raise ValueError("a" "b")
    raise ValueError(f"{x}")
    raise ValueError("{}".format(x))
    raise ValueError(b"{}".format(x))
    raise ValueError(1 .format(x))
    raise ValueError(x.format(x))
    raise ValueError(f"{x}".format(x))
    raise ValueError(msg="keyword")
    raise ValueError(*"starred")
    raise cast("A", x)
    raise typing.cast("A", x)
    raise x.y("attribute") from None
    raise ValueError(("parenthesized"))
