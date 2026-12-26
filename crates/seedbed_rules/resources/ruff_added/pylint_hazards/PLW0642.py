import abc
from builtins import classmethod as class_method


class C:
    @staticmethod
    def __new__(cls):
        cls = 1

    def __init_subclass__(cls):
        cls = 1

    def __class_getitem__(self):
        self = 1

    @class_method
    def aliased(cls):
        cls = 1

    @abc.abstractclassmethod
    def abstract(cls):
        cls = 1

    @abc.abstractstaticmethod
    def static(self):
        self = 1

    @classmethod
    def wrong(self):
        self = 1

    @other()
    def decorated(self):
        if self:
            for _ in []:
                self: int
        self.a = 1
        self[0] = 1
        (self := 1)

        def inner():
            self = 1

        class Inner:
            self = 1

        for self in []:
            pass
        with a as self:
            pass

    async def later(self):
        self = 1

    def keyword_only(*, self):
        self = 1

    if True:
        def nested(self):
            self = 1


def outer(self):
    self = 1
