a = 1
print(not not a)
print(not (not a))
print(not not not a)
if not not a:
    pass
b: "Annotated[int, not not a]" = 1
c: "not (not a)"
