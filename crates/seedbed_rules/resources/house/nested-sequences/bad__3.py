a = [(1, 2)]
b = ([1], 2)
c = {(1, 2)}
d = [(x, x) for x in y]
e = {(x,) for x in y}
f = list([x] for x in y)
g = [[x for x in y] for y in z]
for h in ((1, 2), (3, 4)):
    pass
