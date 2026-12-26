import builtins

count: int = 3
ratio: float = 2.0
text: "int" = 1
implicit = int("3")
rebound = 1
rebound = 2
walrus = (inner := 5)


def typed() -> int:
    return 1


def run(a: int, *b: int, c: "int" = 0):
    round(a)
    round(b)
    round(c)
    round(a, 0)
    round(a, -1)
    round(a, None)
    round(a, a)
    round(a, ndigits=2)
    round(number=a)
    round(a, 99999999999999999999)
    round(a, True)
    round(a, 1, 2)
    round(*a)
    round(a, **{})
    round(a, extra=1)
    builtins.round(a)


round(count)
round(ratio)
round(text)
round(implicit)
round(rebound)
round(inner)
round(typed)
round(1)
round(-1)
round(1 + 1)
round(1.5)
round(len("a"))
round(True)


def shadowed(round):
    round(1)


values: list["round(1)"]
