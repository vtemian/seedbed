from typing import Dict
import typing as t

a: "list(x for x in y)"
b: "set([x for x in y])"
c: "dict((x, 1) for x in y)"
d: "dict([(x, 1) for x in y])"
e: "set([1])"
f: "dict([(1, 2)])"
g: "dict()"
h: "tuple([1])"
i: "list((1,))"
j: "list([x for x in y])"
k: "reversed(sorted(y))"
l: "set(list(y))"
m: "sorted(y[::-1])"
n: "[x for x in y]"
o: "{k: v for k, v in y}"
p: "map(lambda x: x, y)"
q: "dict({})"
r: "any([x for x in y])"
s: "{x: 1 for x in y}"
u: "list(map(lambda x: x, y))"
list(x for (x) in y)
list((a, b) for a, b in y)
list((a, b) for (a, b) in y)
list([a, b] for a, b in y)
dict([(1, 2)], a=1)
dict(**kwargs)
dict(a=1, **kwargs)
dict(a=1)
tuple({x for x in y})
tuple(x for x in y)
sorted(sorted(y, key=f, reverse=True), reverse=True, key=f)
sorted(sorted(y, key=f), key=g)
reversed(y[::-True])
reversed(y[::-0x1])
reversed(y[1::-1])
map(lambda x: lambda: x, y)
map(lambda x: lambda x: x, y)
map(lambda x: [x for x in x], y)
map(lambda x=1: x, y)
map(lambda *x: x, y)
map(lambda x: x, *y)
map(lambda x: x, (z := y))
map(lambda x: (yield x), y)
map(lambda x: x)
foo(a=map(lambda x: x, y))
list(a=map(lambda x: x, y))
set(map(lambda x: x, y), 1)
dict(map(lambda x: (x, x), y))
dict(map(lambda x: {x, x}, y))
all({x for x in y})
any(x async for x in y)
any([await x for x in y])
any([x for x in y], 1)
max([x for x in y])
{k: v.attr for k in y}
{k: k for k in y}
{k: (k, 1) for k in y}
{k: f"{k}" for k in y}
{k: [] for k in y}
{(a, b): 1 for a, b in y}
{(b, a): 1 for a, b in y}
{k.x: 1 for k.x in y}


def items(one: dict, two: Dict[str, int], three: t.Dict, four: list, **five):
    six = {}
    seven: dict = load()
    eight = dict(load())
    nine = load()
    ten, eleven = {}, []
    with {} as twelve:
        pass
    if thirteen := {**a}:
        pass
    [(k, v) for k, v in one.items()]
    [(k, v) for k, v in two.items()]
    [(k, v) for k, v in three.items()]
    [(k, v) for k, v in four.items()]
    [(k, v) for k, v in five.items()]
    [(k, v) for k, v in six.items()]
    [(k, v) for k, v in seven.items()]
    [(k, v) for k, v in eight.items()]
    [(k, v) for k, v in nine.items()]
    [(k, v) for k, v in ten.items()]
    [(k, v) for k, v in eleven.items()]
    [(k, v) for k, v in twelve.items()]
    [(k, v) for k, v in thirteen.items()]
    {x for x in one.items()}
    [x for x, y in one.items()]
    [(x, y) for x, y in nine.items()]


def shadowed(y):
    list(x for x in y)
    set([1])
    [x for x in y]
    list = None


def later():
    tuple([1])
    map(lambda x: x, y)


class Body:
    set = 1
    a = set([1])

    def method(self):
        set([1])


before = [x for x in y]
list = list(x for x in y)
after = [x for x in y]


def map(*a):
    pass
