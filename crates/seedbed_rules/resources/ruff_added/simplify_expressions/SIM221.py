a = b = 1
print(a or not a)
print(not a or b or a)
print(a or a or not a or not a)
print(a.b or not a.b)
print(a or not a or f())
print(a or not a or b[0])
print(a or not a or list())
print(a or not a or b)
print(a or not (a or b))
x: "Annotated[int, a or not a]" = 1
