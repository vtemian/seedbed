import enum
from enum import Enum, auto


class A(Enum):
    X = 1
    Y = 0x1
    Z = True
    W = 1.0
    S = "a"
    T = 'a'
    U = "a" ""
    P = (1, 2)
    Q = 1, 2
    R = auto(), 2
    V = auto(), 2
    M = enum.auto()
    N = enum.auto()
    O = f"x"
    K = f"x"
    L = [a.b, c]
    J = [a.b, c]
    H = ...
    I = ...


class B(enum.Enum):
    A: int = 1
    B = 1
    C = 1
    D = -1
    E = -1


class C(enum.IntEnum):
    A = 1
    B = 1
