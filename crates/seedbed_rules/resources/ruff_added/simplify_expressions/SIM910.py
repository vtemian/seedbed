from typing import Dict

d = {}
print(d.get(1, None))
print(d.get(1, None, 2))
print(d.get(1, default=None))
print({}.get(1, None))
print({a: a for a in d}.get(1, None))
print(dict().get(1, None))
print(other.get(1, None))
d = 1
print(d.get(1, None))
e = {}
del e
print(e.get(1, None))


def first(a: Dict, **b):
    print(a.get(1, None), b.get(1, None))
    print(late.get(1, None))
    c = {}
    c = c.get(1, None)


def second() -> dict:
    return second.get(1, None)


late = {}
with x() as w:
    w.get(1, None)
for f in {}.get(1, None):
    f.get(1, None)
g = {}
x: "Annotated[int, g.get(1, None)]" = 1
if other:
    h = {}
else:
    h = []
print(h.get(1, None))


def shadow():
    global g
    print(g.get(1, None))
