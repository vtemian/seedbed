def check(a, b):
    if not a == b:
        raise ValueError
    elif not a == b:
        print(a)
    if a:
        pass
    elif not a == b:
        raise ValueError
    if not a == b:
        print(b)
        raise ValueError
    print(not (a == b))
    print(not a == b == 1)
    print([x for x in a if not x == b])
    print(lambda: not a == b)
    x: "Annotated[int, not a == b]" = 1
    return x


class Thing:
    def __eq__(self, other):
        return not self.a == other

    def __lt__(self, other):
        return [not x == other for x in self]

    def __ge__(self, other, flag=not 1 == 2):
        def inner():
            return not self == other

        return lambda: not self == other

    def same(self, other):
        return not self.a == other


value: "not (a == b)"


def guard(a, b):
    if a:
        x = 1
    elif not a == b:
        x = 2
    else:
        raise ValueError
