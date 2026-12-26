import builtins

for i, x in enumerate(xs):
    pass
else:
    print(xs[i])

for i, x in enumerate(xs, 0):
    print(xs[i])
    xs[i] = 1
    print(xs[i])

for i, x in enumerate(xs, start=1):
    print(xs[i])

for i, x in enumerate(xs, start=0):
    print(xs[i])
    i += 1
    print(xs[i])

for i, x in builtins.enumerate(xs):
    print(xs[i])

for i, x in enumerate(sequence=xs):
    print(xs[i])

[xs[i] for i, x in enumerate(xs) if xs[i]]
[xs[i] for a in b for i, x in enumerate(xs)]
{xs[i]: xs[i] for i, x in enumerate(xs)}
(xs[i] for i, x in enumerate(xs))


def f(enumerate):
    for i, x in enumerate(xs):
        print(xs[i])
