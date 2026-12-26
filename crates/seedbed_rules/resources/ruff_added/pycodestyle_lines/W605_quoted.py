a: "'\d'"
b: "x['\d', r'\d', b'\d', f'\d{1}', f'{y}\d' '\d']"
c: "\u0078['\d']"
d: "x['\\d']"
e: """x[
'\d',
'''\d''']"""
f: "x[\"\d\"]"
g: "x" "['\d']"
def h(a: "x['\d']") -> "y['\d']":
    z: "x['\d']" = 1
i: r"x['\d']"
j: r"'\d'"
k: "x[\"'\d'\"]"
l: "x['y[\"\d\"]']"
from typing import cast, Literal
cast("x['\d']", 1)
m: "Literal['\d']"
n: x["y['\d']"]
o: "x['\d\q', '\d']"
p: "  x['\d']"
q: "f(f'\d{y:\d}')"
f"{x} \d"
