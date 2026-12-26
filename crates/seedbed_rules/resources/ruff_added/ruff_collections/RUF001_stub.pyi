from typing import List, cast, Annotated, TypeVar, Literal, Optional, TypeAlias
class C(List["А"]): ...
class D(Annotated["А", "А"]): ...
class E(dict["А", "А"], k="А"): ...
b: Annotated["А", "А"]
c: List["А"]
d = Optional["А"]
T = TypeVar("T", "А", bound="А")
A: TypeAlias = "А"
B: TypeAlias = List["А"]
type F = "А"
type G = List["А"]
def f[T: "А"](a: "А" = "А") -> List["А"]: ...
cast(typ="А", val=1)
