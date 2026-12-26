a = b = 1
print(False if a else True)
print(False if a else False)
x: "Annotated[int, False if a else True]" = 1
