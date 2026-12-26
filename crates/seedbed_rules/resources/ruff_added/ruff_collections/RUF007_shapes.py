from itertools import pairwise

x = [1, 2]
zip(x, x[1:])
zip(x[0:], x[1:], strict=False)
zip(x[2:], x[3:None:1])
zip(x[-1:], x[0:])
zip(x, x[1::2])
zip(x, y[1:])
zip(x[:5], x[1:])
a: "zip(x, x[1:])"
