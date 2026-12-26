a = b = x = 1


def f():
    return 1


print(a and False)
print(False and a)
print(a and False and b)
print((a) and False)
print(((a and b)) and (False) and x)
print([] and a and False)
print(a and [1] and b)
print(f() and False)
print(f() and False and b)
if a and False:
    pass
elif (a and f()) and (b and (False)):
    pass
while not (x and False):
    pass
assert a and False, a and False
print(1 if a and False else 2, [c for c in a if c and False])
print(bool(a and False), bool(b, a and False), int(a and False))
match a:
    case 1 if a and False:
        pass
if g(a and False):
    pass
if (y := a and False):
    pass
if a and (b and False):
    pass
if a + (b and False):
    pass
print(a and f"")
print(a and f"{b}")
print(a and f"{1}")
print(a and f"{''}")
print(a and f"{''=}")
print(a and f"{''!r}")
print(a and f"{''}" "")
print(a and f"{f''}x")
print(a and f"{b if a else 1}")
print(a and f"{'' if a else ''}")
print(a and f"{(c := 1)}")
print(a and f"{ {} }{b}")
print(a and f"{b:>10}")
print(a and f"{1:>10}")
print(a and f"{b''}")
print(a and list())
print(a and list([]))
print(a and set(""))
print(a and tuple(1))
print(a and dict(a=1))
print(a and frozenset(b))
print(a and [*b])
print(a and [*b, 1])
print(a and {**b})
print(a and {})
print(a and 0.0)
print(a and 0j)
print(a and 0x0)
print(a and ...)
print(a and None)
print(a and b"x")
print(a and (i for i in b))
print(
    a
    and (  # one
        (False)
    )
)
x: "Annotated[int, a and False]" = 1
value: "a and False"
if a:
    pass
elif b and False:
    pass
