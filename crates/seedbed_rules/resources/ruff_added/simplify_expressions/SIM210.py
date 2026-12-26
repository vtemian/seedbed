a = b = 1
print(True if a else False)
print(True if a == b else False)
print((True) if a else (False))
print(1 if a else 0)
print(True if a else True)
x: "Annotated[int, True if a else False]" = 1
