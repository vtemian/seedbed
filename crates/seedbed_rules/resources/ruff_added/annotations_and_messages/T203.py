import sys
import pprint as pp
from pprint import pprint
from sys import stderr as err

print("x", file=sys.stdout)
print("x", file=err)
print("x", file=None)
print("x", file=handle)
print("x", file=sys.__stdout__)
pprint("x", stream=sys.stderr)
pp.pprint("x", stream=None)
pprint("x", stream=handle)
pprint("x", file=handle)
value: "print('quoted')"
other: "pprint(1)"


def f(print):
    print("shadowed")
