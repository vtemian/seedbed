def a():
    index = 0
    for x in y:
        index += 1


def b():
    index: int = 0
    for x in y:
        index += 1


def c():
    first, index = 1, 0
    for x in y:
        index += 1


def d():
    index = 0
    for x in y:
        index += 1
    print(index)


def e():
    index = 0
    for x in y:
        index += 1
    index = 5
    print(index)


def f():
    index = 0
    for x in y:
        index += 1
        for z in x:
            continue


def g():
    index = 0
    for x in y:
        def inner():
            for z in x:
                continue

        index += 1


def h():
    index = 0

    def inner():
        return index

    for x in y:
        index += 1


def i():
    with q as index:
        pass
    index = 0
    for x in y:
        print(index)
        index += 1


index = 0
for x in y:
    index += 1

(walrus := 0)
for x in y:
    walrus += 1
