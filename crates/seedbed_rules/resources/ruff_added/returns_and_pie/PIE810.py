from typing import Tuple

a = x.startswith("a") or x.startswith("b")
b = x.startswith("a") or x.endswith("b") or x.startswith("c") or x.endswith("d")
c = x.startswith("a") and x.startswith("b")
d = x.startswith("a") or y.startswith("b")
e = x.startswith("a", 1) or x.startswith("b")
f = x.y.startswith("a") or x.y.startswith("b")

TUPLE = ("a", "b")
g = x.startswith(TUPLE) or x.startswith("c")
h = x.startswith(("a",)) or x.startswith("c")


def i(p: tuple, q: "tuple", r: Tuple[str], *s, t: str = "x"):
    x.startswith(p) or x.startswith("c")
    x.startswith(q) or x.startswith("c")
    x.startswith(r) or x.startswith("c")
    x.startswith(s) or x.startswith("c")
    x.startswith(t) or x.startswith("c")


u, v = ("a",), "b"
x.startswith(u) or x.startswith("c")
x.startswith(v) or x.startswith("c")
w = tuple("ab")
x.startswith(w) or x.startswith("c")
y: tuple = ()
x.startswith(y) or x.startswith("c")
z = () if x else ()
x.startswith(z) or x.startswith("c")
s = "a" + "b"
x.startswith(s) or x.startswith("c")
later = 1
x.startswith(after) or x.startswith("c")
after = ()
q: "x.startswith('a') or x.startswith('b')"


def m():
    x.startswith(deferred) or x.startswith("c")


deferred = ()
