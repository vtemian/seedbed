from x import *


class A:
    def __hash__(self):
        raise NotImplementedError

    def __hash__(self):
        pass

    @staticmethod
    def __init__():
        return 1


class B(object):
    __slots__ = ["a"]

    def __init__(self):
        self.b = 1


__all__ = list(["a"])
