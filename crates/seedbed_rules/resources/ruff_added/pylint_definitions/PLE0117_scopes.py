def outer():
    a = 1

    def inner():
        nonlocal a, later, missing, b

        def deeper():
            nonlocal a, missing, __class__

    later = 2
    global b


def annotated():
    d: int

    def inner():
        nonlocal d


def deleted():
    del e

    def inner():
        nonlocal e


def classes():
    class Holder:
        f = 1
        nonlocal g, h

        def method(self):
            nonlocal f, g, __class__

    g = 1


class Top:
    nonlocal __class__
    i = 1

    def method(self):
        nonlocal i, __class__

        def inner():
            nonlocal __class__


def comprehension():
    [(j := 1) for _ in range(1)]

    def inner():
        nonlocal j


def handler():
    try:
        pass
    except ValueError as k:
        pass
    for m in n:
        pass
    import o.p
    from q import r as s

    def inner():
        nonlocal k, m, o, s, r


def chain():
    def middle():
        nonlocal t
        t = 1

    def other():
        u = 1

        def inner():
            nonlocal u

            def last():
                nonlocal u
