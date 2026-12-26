d = {}
print(zip(d.keys(), d.values()))
print(zip(d.keys(), d.values(), strict=True))
print(zip(d.keys(), d.values(), other=True))
print(zip(d.keys(), d.values(), **d))
print(zip(d.keys(), e.values()))
print(zip(d.values(), d.keys()))
print(zip(d.keys(1), d.values()))


def f(a: dict, b):
    zip(a.keys(), a.values())
    zip(b.keys(), b.values())


x: "Annotated[int, zip(d.keys(), d.values())]" = 1


def g(zip):
    zip(d.keys(), d.values())
