def read_before():
    a: int
    print(a)
    a, b = x
    return b


def in_value():
    a: int
    (a, b) = a
    return b


def augmented():
    (log, zz) = x

    def inner():
        log += "a"
        log(1)
