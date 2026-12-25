from speedups import plain


def plain():
    return 1


if __debug__:
    def guarded():
        return 2


class Holder:
    try:
        def method(self):
            return 3
    except ValueError:
        pass


def outer():
    value = 1
    print(value)


if __debug__:
    def wrapper():
        def inside():
            return 4

        inside()
        print()
