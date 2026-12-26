import builtins
from builtins import int, str
from dataclasses import dataclass


@dataclass
class A:
    a: int = int("1")
    b: str = make()
    c: builtins.str = make()
    d: float = float("1")
    e: float = make()
