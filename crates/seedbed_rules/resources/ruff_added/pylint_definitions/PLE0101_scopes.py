import abc
import builtins


class Plain:
    def __init__(self):
        if self.a:
            return 1
        return None

    async def __init__(self):
        return 2


class Decorated:
    @staticmethod
    def __init__():
        return 4

    @builtins.classmethod
    def __init__(cls):
        return 5

    @abc.abstractstaticmethod
    def __init__():
        return 6

    @wrapped()
    def __init__(self):
        return 7


class Nested:
    def __init__(self):
        def inner():
            return 8

        class Other:
            def __init__(self):
                return 9


def __init__(self):
    return 10


class Conditional:
    if True:

        def __init__(self):
            return 11
