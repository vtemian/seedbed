for k, v in d.items():
    print(d[k])
    d[k] = d[k] + 1
    print(d[k])

for k, v in d.items():
    if x:
        print(d[k])
    v = 1
    print(d[k])

for k, v in d.items():
    x: d[k]
    y: int = d[k]
    z += d[k]
    del x
    print(d[k])
    del d[k]
    print(d[k])

for k, v in d.items():
    pass
else:
    print(d[k])

for k, _ in d.items():
    print(d[k])

for [k, v] in d.items():
    print(d[k])

for (k, v) in d.items():

    def f(a=d[k]):
        return d[k]

[d[k] for k, v in d.items() if d[k]]
{d[k]: 1 for k, v in d.items()}
{1: d[k] for k, v in d.items()}
[d[k] for x in y for k, v in d.items()]
(d[k] for k, v in d.items() for x in d[k])


async def g():
    async for k, v in d.items():
        print(d[k])
