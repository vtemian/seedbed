import abc
from builtins import staticmethod as static


class Shape:
    @staticmethod
    def plain(self, other):
        pass

    @abc.abstractstaticmethod
    def abstract(cls):
        pass

    @static
    def renamed(self: int = 1, /):
        pass

    @staticmethod
    def __new__(cls):
        pass

    def __new__(self):
        pass

    def __new__(cls):
        pass

    @classmethod
    def __new__(self):
        pass

    @staticmethod
    def keyword_only(*, self):
        pass

    @staticmethod
    def variadic(*self):
        pass


@staticmethod
def free(self):
    pass
