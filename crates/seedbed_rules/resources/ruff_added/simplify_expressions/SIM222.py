a = b = x = 1


def f():
    return 1


print(a or True)
print(True or a)
print(a or True or b)
print((a) or True)
print(((a or b)) or (True) or x)
print([] or a or True)
print(a or [1] or b)
print(f() or True)
print(f() or True or b)
if a or True:
    pass
elif (a or f()) or (b or (True)):
    pass
while not (x or True):
    pass
assert a or True, a or True
print(1 if a or True else 2, [c for c in a if c or True])
print(bool(a or True), bool(b, a or True), int(a or True))
match a:
    case 1 if a or True:
        pass
if g(a or True):
    pass
if (y := a or True):
    pass
if a and (b or True):
    pass
if a + (b or True):
    pass
print(a or f"")
print(a or f"{b}")
print(a or f"{1}")
print(a or f"{''}")
print(a or f"{''=}")
print(a or f"{''!r}")
print(a or f"{''}" "")
print(a or f"{f''}x")
print(a or f"{b if a else 1}")
print(a or f"{'' if a else ''}")
print(a or f"{(c := 1)}")
print(a or f"{ {} }{b}")
print(a or f"{b:>10}")
print(a or f"{1:>10}")
print(a or f"{b''}")
print(a or list())
print(a or list([]))
print(a or set(""))
print(a or tuple(1))
print(a or dict(a=1))
print(a or frozenset(b))
print(a or [*b])
print(a or [*b, 1])
print(a or {**b})
print(a or {})
print(a or 0.0)
print(a or 0j)
print(a or 0x0)
print(a or ...)
print(a or None)
print(a or b"x")
print(a or (i for i in b))
print(
    a
    or (  # one
        (True)
    )
)
x: "Annotated[int, a or True]" = 1
value: "a or True"
if a:
    pass
elif b or True:
    pass
