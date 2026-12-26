def used_after():
    for x in range(3):
        yield x
    print(x)


def used_before(seq):
    print(x)
    for x in seq:
        yield x


def closure(seq):
    for x in seq:
        yield x

    def inner():
        return x


def global_name(seq):
    global g
    for g in seq:
        yield g


def global_read(seq):
    global h
    for h in seq:
        yield h
    return h


h = 1
print(h)


def pairs(seq):
    for a, (b, c) in seq:
        yield a, (b, c)


def deleted(seq):
    x = 1
    print(x)
    del x
    for x in seq:
        yield x


def declared(seq):
    for x in seq:
        yield (x)


async def coroutine(seq):
    for x in seq:
        yield x


def inside(seq):
    lambda: None
    with seq:
        for x in (yield seq):
            yield x
