import functools
from functools import singledispatch


class A:
    @singledispatch
    def plain(self, a):
        pass

    @functools.singledispatch
    @staticmethod
    def static(a):
        pass

    @singledispatch
    @classmethod
    def of_class(cls, a):
        pass

    @singledispatch
    def __new__(cls, a):
        pass

    @singledispatch
    def __init_subclass__(cls):
        pass

    @singledispatch(x)
    def called(self):
        pass

    if True:

        @singledispatch
        async def nested(self):
            pass

    def outer(self):
        @singledispatch
        def inner(a):
            pass


@singledispatch
def function(a):
    pass
