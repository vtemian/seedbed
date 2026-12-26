import builtins


class A(builtins.object, metaclass=M):
    __slots__ = {"a": "doc", "b": "doc"}
    __slots__ += {"c"}

    def __init__(self):
        self.a = self.b = 1
        self.d = 1
        self.e: int
        self.f += 1
        if x:
            self.g = 1
        other.h = 1

    async def __init__(self):
        self.i = 1

    def later(self):
        self.j = 1


class B:
    __slots__: tuple = ["a"]

    @d.setter
    def d(self, value):
        pass

    def __init__(self):
        self.d = 1
        self.e = 1


class C:
    __slots__ = "a"

    def __init__(self):
        self.d = 1


class D:
    __slots__ = ["a", b]

    def __init__(self):
        self.d = 1


class E:
    __slots__ = ["__dict__"]

    def __init__(self):
        self.d = 1


class F:
    __slots__ = {**x, "a": 1}

    def __init__(self):
        self.d = 1


class G(Base):
    __slots__ = ["a"]

    def __init__(self):
        self.d = 1


class H(object):
    __slots__ = ["a"]
    __slots__ = x

    def __init__(self):
        self.d = 1
