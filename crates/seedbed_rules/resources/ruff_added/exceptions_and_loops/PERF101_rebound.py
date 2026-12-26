xs = [1]
for x in list(xs):
    xs = g(x)

ys = [1]
for ys in list(ys):
    pass

zs = [1]
for x in list(zs):
    del zs

ws = g()
for x in list(ws):
    ws = [1]

vs = [1]
for x in list(vs):
    pass
vs = g()

try:
    pass
except E as vs:
    for x in list(vs):
        pass
