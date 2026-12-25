from speedups import plain


def plain():
    return 1


if __debug__:
    def guarded():
        return 2


if __debug__:
    def wrapper():
        def inside():
            return 3

        value = inside()
        print(value)
        return value


plain()
guarded()
wrapper()
