import sys
from sys import version_info as info
import sys as system

x = 1
x == -1
x == +1
x == -0
x == -0.0
x == 0.0
x == -1.0
x == ~1
x == ~0
x == 1j
x == 0x1
x == 0x10
x == 1_000
x == 100000000000000000000000
x == 2 == x
x < 5 < 10
x == -5
x == - -5
x == (not 5)
x == "magic"
x == b"magic"
sys.version_info >= (3, 8)
sys.version_info[0] == 3
info[0] == 3
system.implementation.version[0] == 3
sys.implementation.name == 3
sys.hexversion == 3
3 == sys.version
value: "x == 7"


def later(a):
    return a == 10 or a != -10.5
