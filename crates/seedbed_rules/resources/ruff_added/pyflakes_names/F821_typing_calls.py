import typing as t
from typing import NewType, TypeVar, cast

import _typeshed
from _typeshed import TypeAlias
from mymod import Annotated, Literal

x = None
rest = ()


def quoted(a: "cast('A1', x)", b: "list[cast('A2', x == None)]"):
    c: "cast('A3', x)" = 1
    return c


cast("cast('B1', x)", x)
cast("list[TypeVar('T', 'B2')]", x)
cast("f('no', t.cast('B3', 'no'))", x)
cast("Literal['C1']", x)
cast("f(list['C2'])", x)
cast("Annotated[int, list['C3']]", x)
cast("t.Annotated['C4', 'no']", x)
cast("list[t.Literal['no', cast('no', 1)]]", x)
cast("f(list['f(list[\"C5\"], [\"no\"])'])", x)
TypeVar("T", "int", *rest, "D1")
NewType(*rest, "D2")
cast(*rest, "no")
_typeshed.cast("E1", x)
alias: TypeAlias = "E2"


def local():
    from typing import Optional

    cast("Literal[Optional['F1'], 'F2']", x)


cast("Optional['no']", x)
