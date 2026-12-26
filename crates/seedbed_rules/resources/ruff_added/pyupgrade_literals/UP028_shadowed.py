def itself(y):
    for x in x:
        yield x


def handler(y):
    try:
        pass
    except E as x:
        print(x)
    for x in y:
        yield x


def read_before(y):
    x = 1
    print(x)
    for x in y:
        yield x


def deleted(y):
    for x in y:
        yield x
    del x
