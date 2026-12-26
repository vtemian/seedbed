def rebinds(value):
    a: "c" = (a := value)


def binds():
    b: int = (b := 1)


def reads():
    c: c = 1
