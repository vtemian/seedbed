from typing import Tuple


def parameters(x, p: tuple, q: Tuple[str], *s):
    a = x.startswith(p) or x.startswith("c")
    b = x.startswith(q) or x.startswith("c")
    c = x.startswith(s) or x.startswith("c")
    tuple = 1
    return a, b, c


f = lambda x, *s: x.startswith(s) or x.startswith("c")
g = lambda **s: [s[k] for k in s.keys()]
