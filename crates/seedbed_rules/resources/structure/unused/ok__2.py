from os import sep as separator

__all__ = ["exported"]


def exported():
    return 1


def by_name():
    return 2


def asked():
    return 3


def sep():
    return 4


class Shape:
    def __init__(self):
        self.width = 1


def show(target):
    total = 1
    spare = 2
    print("%(total)s" % locals(), "{spare!r:>4}".format(**locals()))
    match target:
        case Shape(width=1):
            return separator
    return getattr(target, "by_name", None), hasattr(target, "asked")


show(1)
