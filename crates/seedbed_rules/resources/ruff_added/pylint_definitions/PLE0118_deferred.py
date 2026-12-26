from typing import Annotated, Literal


def outer():
    x: b
    y: b = 1
    self.z: list[b] = 1
    (w): b
    v: "b" = 1
    u: Annotated[b, b]
    s: Literal[b]

    def f(a: b, *c: b) -> b:
        pass

    if x:
        r: b
    global b


class K:
    v: b | None
    t: list[b]

    def m(self) -> b:
        pass

    global b


def walrus(y):
    x = [(b := i) for i in y]
    z = {(b := i): (b := i) for i in y}
    global b


def many():
    print(c)
    global c
    print(c)
    global c
    c = 1
