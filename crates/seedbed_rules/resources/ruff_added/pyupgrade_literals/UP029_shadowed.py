def annotated():
    str: int
    from builtins import str

    return str


def declared():
    global str
    from builtins import str

    return str


def plain():
    from builtins import str

    return str


def assigned():
    str = 1
    from builtins import str

    return str
