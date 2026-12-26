import enum
import functools


class A(enum.Enum):
    class In(A, str):
        @functools.cache
        def m(self): pass


class B(enum.Enum):
    class In(B, str):
        @functools.cache
        def m(self): pass
    x = 1
