import typing
from typing import ParamSpec, TypeVar
import typing_extensions

T_co = TypeVar("T_co")
T_contra = TypeVar(name="T_contra")
T = TypeVar("T", covariant=True)
T = TypeVar("T", contravariant=True)
T_co = TypeVar("T_co", covariant=False)
T_co = TypeVar("T_co", covariant=1)
T_co = TypeVar("T_co", covariant=True, contravariant=True)
T = TypeVar("T", covariant=True, contravariant=True)
T_co_co = typing.ParamSpec("T_co_co")
P = typing_extensions.ParamSpec("P", covariant=True)
T = U = TypeVar("T", covariant=True)
holder.T = TypeVar("T", covariant=True)
T: int = TypeVar("T", covariant=True)
TypeVar("T", covariant=True)
T = TypeVar(f"T", covariant=True)
T = TypeVar(*names, covariant=True)
T = NewType("T_co", int)
T = (TypeVar)("T", covariant=True)


def late():
    T = TypeVar("T", covariant=True)
