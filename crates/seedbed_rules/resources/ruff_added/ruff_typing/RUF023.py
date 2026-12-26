class A:
    __slots__ = {"b": "", **{}}


class B:
    __slots__: tuple = ("b", "a")

    if True:
        __slots__ = {"b", "a"}

    def method(self):
        __slots__ = ["b", "a"]


class C:
    __slots__ = x = ["b", "a"]


class D:
    __slots__ += ["b", "a"]


__slots__ = ["b", "a"]
