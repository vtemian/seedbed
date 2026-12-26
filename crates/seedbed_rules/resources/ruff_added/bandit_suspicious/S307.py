import builtins
from os import *

eval("1")
builtins.eval("1")
x: eval("1") = 1
y = eval
map(eval, [])


def f(a: "eval('1')") -> eval("2"):
    return a


@eval
def g():
    pass
