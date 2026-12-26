from dataclasses import dataclass
from enum import Enum


class A(Enum):
    @dataclass
    class In(A, str):
        x: int


class B(Enum):
    @dataclass
    class In(B, str):
        x: int
    y = 1


@dataclass
class C(Enum):
    x: int
