import os
import sys as system
from typing import Any, Optional


def positional(a, b, /, c, d=1, *args, e, f=2, **kwargs):
    return a + b + c + d + e + f


def annotated(a: int, b: str = "x", *args: int, c: Optional[int] = None, **kw: Any) -> dict:
    return {"a": a, "b": b, "c": c, "args": args, "kw": kw}


def starred(*args: *tuple[int, ...]) -> None:
    pass


def keyword_only(*, key, other=3):
    return key, other


def defaults(a=[], b={}, c=(1, 2), d=lambda x: x):
    return a, b, c, d(1)
