def f():
    # why
    return 1


def g():
    @wraps(f)
    def h():
        pass


def i(): \
    pass


lambda: 0
