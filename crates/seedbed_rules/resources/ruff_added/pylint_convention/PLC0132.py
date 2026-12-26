import typing
from typing import NewType, ParamSpec, TypeVar, TypeVarTuple

T = TypeVar("U")
P = ParamSpec(name="Q")
Ts = TypeVarTuple("T")
N = NewType("M", int)
T = typing.TypeVar("T")
T = U = TypeVar("V")
T, U = TypeVar("V")
holder.T = TypeVar("V")
T: int = TypeVar("V")
T = TypeVar(f"V")
T = TypeVar()
T = other("V")
T = (
    TypeVar("V")
)
