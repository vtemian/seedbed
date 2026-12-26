a, b, c, d = 1, 2, 3, 4
x = a or b and c
x = (a or b and c)
x = a or (b and c)
x = a or (
    b and c
)
x = (a) and b or c
x = a or (b) and c
x = a or ((b and c))
x: "a or b and c" = 1
x = print(a or b and c, f"{a or b and c}")
if d or b and c or a and (d or b and a):
    pass
