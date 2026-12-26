import builtins
from builtins import int, str, type

if b == str: pass
if b == builtins.str: pass
if type(b) == int: pass
if b == float: pass


def f(a):
    from other import type
    return type(a) == int
