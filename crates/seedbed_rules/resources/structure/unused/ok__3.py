__version__ = "1"
_spare = 1

for _ in (1, 2):
    pass


def __getattr__(name):
    return name


class Kind(type):
    def __new__(cls):
        return cls

    def __init__(self, _unused):
        self.__dict__ = {}


print(Kind)
