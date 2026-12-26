from typing import cast


class C:
    def method(self, y):
        x: "super.f()" = 1
        cast("super.f()", y)
        z: super.f()

        def inner(a: "super.g()"):
            pass

    def header(self, a: "super.f()") -> "super.g()":
        pass


def plain():
    x: "super.f()" = 1
