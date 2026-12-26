import builtins


class A:
    def __eq__(self, other, /):
        pass

    def __eq__(self, /, other):
        pass

    def __eq__(self, /):
        pass

    def __round__(self, a=1, b=2):
        pass

    def __round__(self, a, b):
        pass

    def __pow__(self, a, b=1, c=2):
        pass

    def __pow__(*args):
        pass

    def __pow__(self, a, b, c, *d):
        pass

    def __exit__(self, *args):
        pass

    def __exit__(self, a=1, b=2):
        pass

    @builtins.staticmethod
    def __bool__(x):
        pass

    @staticmethod
    def __eq__(x):
        pass

    @classmethod
    def __class_getitem__(cls, a, b):
        pass

    async def __aenter__(self, a):
        pass

    def __len__(self, *, a):
        pass

    def __len__(self, a, **b):
        pass


def __eq__(self):
    pass
