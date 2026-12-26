a = b = 1
print(b if not a else a)
print((b + 1) if not (a) else (a))
print(b if not a.c else a.c)
print(b if not a else b)
x: "Annotated[int, b if not a else a]" = 1
