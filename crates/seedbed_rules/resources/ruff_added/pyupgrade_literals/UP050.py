import builtins


class A(metaclass=builtins.type):
    pass


class B(object, metaclass=type):
    pass


class C(metaclass=type()):
    pass


def f(type):
    class D(metaclass=type):
        pass
