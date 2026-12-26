def before(a):
    dict.fromkeys(a, [])
    dict = 1


def after(a):
    dict = 1
    dict.fromkeys(a, [])


def annotated(a):
    dict: int
    dict.fromkeys(a, [])


def value(a):
    dict.fromkeys(a, list())
    list = 1


def later(a):
    dict.fromkeys(a, set())


def set():
    pass
