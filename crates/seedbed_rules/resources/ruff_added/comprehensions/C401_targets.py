[list([1]) for list in z]
[set(x for x in y) for set in z]
{map(lambda x: x, y): 1 for map in z}
[x for dict in z if dict()]
[x for tuple in tuple([1])]
[lambda: reversed(sorted(x)) for reversed in z]
[x for a in z for b in list([1]) for list in z]
for list in list([1]):
    list([1])
for set in z:
    set(x for x in y)
else:
    set([1])
for reversed in z:
    reversed(sorted(x))
for map in z:
    map(lambda x: x, y)


async def read():
    async for dict in z:
        dict()


def loop():
    for frozenset in z:
        pass
    tuple([1])
