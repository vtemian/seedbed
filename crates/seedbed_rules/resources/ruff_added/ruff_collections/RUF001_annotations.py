from typing import List, Literal, cast

a: "А" = 1
b: List["А"] = []
c: Literal["А"] = "А"
d = cast("List[А]", [])


def f(x: "А") -> "А":
    y: "А" = x
    return y


def g(x: "a" "А"):
    pass


class C(List["А"]):
    "Ａ docstring"

    e = b"ascii"
    h = f"{a!r}А{b:>А<3}"
    i = f"{'А' + f'{a}А'}"
    j = "привет мир А"
    k = "Аbc"
    m = "x—А_А"
