import builtins
from builtins import print as shout
import sys

print >> sys.stderr, "a"
print >> x >> y
print << x
x >> print
builtins.print >> x
shout >> x


def shadowed(print):
    print >> x


def local():
    print >> x
    print = 1


class C:
    print = 2
    print >> x

    def m(self):
        print >> x


def quoted(a: "print >> b"): ...
