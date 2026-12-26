x = 1
y: "y"
z = 1


def base():
    class x(x):
        pass


def signature():
    def x(a: x) -> x:
        pass


def deleted():
    x
    del x


def annotated():
    y += "a"


def late():
    class z(late_import):
        pass

    late_import: int = 1


import late_import


def shown():
    print(z)
    z = 1


def builtin():
    print(print)
    print = 1


def inherits():
    class z(z):
        print(z)

    z


import package as alias
import package.part


def through_an_alias():
    alias
    package = 1
