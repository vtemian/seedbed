def scopes(p):
    v0 = 0
    v1 = 1
    v2 = 2
    v3 = 3
    v4 = 4
    v5 = 5
    v6 = 6
    v7 = 7
    def inner(y=1):
        a = b = c = d = e = f = g = h = 1
    async def waits():
        i = 1
    class Inner:
        j = k = 1
    v0 = lambda: (l := 1)
    [m for m in p]
    {n for n in p}
    {o: o for o in p}
    list((z := y) for y in p)


def not_names(p):
    v0 = 0
    v1 = 1
    v2 = 2
    v3 = 3
    v4 = 4
    v5 = 5
    v6 = 6
    v7 = 7
    import os
    from a import b as c
    global shared
    match p:
        case [first, *rest]:
            pass
        case {**others} as whole:
            pass
    try:
        pass
    except KeyError as error:
        pass
    print(shared)


module_0 = 0
module_1 = 1
module_2 = 2
module_3 = 3
module_4 = 4
module_5 = 5
module_6 = 6
module_7 = 7
module_8 = 8
module_9 = 9
module_10 = 10
module_11 = 11


class Fields:
    v0 = 0
    v1 = 1
    v2 = 2
    v3 = 3
    v4 = 4
    v5 = 5
    v6 = 6
    v7 = 7
    v8 = 8
    v9 = 9
    v10 = 10
    v11 = 11
