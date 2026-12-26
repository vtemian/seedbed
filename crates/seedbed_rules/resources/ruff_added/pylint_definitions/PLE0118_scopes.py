print(a)
a = 1
global a


def assigned():
    b = 1
    del b
    global b
    global b


def nested(c=d):
    print(c)

    def inner():
        print(d)
        global d

    global e
    print(e)


class Body:
    f = 1
    global f


def comprehension():
    [g for _ in range(1)]
    lambda: g
    global g


def late():
    if True:
        h = 1
    while True:
        global h


def stars():
    for *i, j in x:
        pass
    with x as k:
        pass
    global i, j, k


def annotations():
    def f(x: m) -> n:
        pass

    value: "o" = 1
    global m, n, o


def attribute():
    p.attr = 1
    import q
    global p


def headers():
    @s1
    def f(x: s2 = s3, *y: s4) -> s5:
        pass

    @s6
    class C(s7, k=s8):
        t: s9 = s10

    lambda q=s11: q
    global s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11


@u1
def top(x: u2 = u3) -> u4:
    pass


class D(u5, k=u6):
    pass


global u1, u2, u3, u4, u5, u6
