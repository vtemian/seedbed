class Plain:
    def __init__(self):
        yield

    def __init__(self):
        x = [(yield) for _ in range(1)]
        f = lambda: (yield)

    def __init__(self):
        def inner(a=(yield)):
            yield

    def __init__(self):
        yield from []


class Static:
    @staticmethod
    def __init__():
        yield


def __init__():
    yield
