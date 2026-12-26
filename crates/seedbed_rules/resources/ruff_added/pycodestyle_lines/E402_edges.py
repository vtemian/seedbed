"""doc"""
from __future__ import annotations
import sys, os
import pytest, site, matplotlib
__all__ = []
sys.path.append("a")
sys.path += ["b"]
os.environ["A"] = "1"
del os.environ["A"]
os.environ.update({})
os.putenv("a", "b")
matplotlib.use("Agg")
pytest.importorskip("x")
site.addsitedir("x")
if sys:
    import a
    x = 1
try:
    y = 1
except ImportError:
    pass
with os:
    z = 1
match sys:
    case _:
        w = 1
import b
"second string"
import c
if 1:
    import d
def f():
    import e
