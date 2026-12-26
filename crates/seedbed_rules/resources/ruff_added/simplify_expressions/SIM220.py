a = b = 1
print(a and not a)
print(not a and b and a)
print(a and a and not a and not a)
print(a.b and not a.b)
print(a and not a and f())
print(a and not a and b[0])
print(a and not a and list())
print(a and not a or b)
print(a and not (a and b))
x: "Annotated[int, a and not a]" = 1
