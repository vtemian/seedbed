def deferred():
    def inner():
        class C:
            nonlocal late

    late = 1


def eager():
    class C:
        nonlocal after

    after = 1


def nested():
    class C:
        class D:
            nonlocal outer_class

        outer_class = 1

    outer_class = 1


class Cell:
    class D:
        nonlocal __class__


class Method:
    def f(self):
        class D:
            nonlocal __class__

    class E:
        def g(self):
            nonlocal __class__


class Deep:
    class D:
        class E:
            nonlocal __class__


def around():
    class C:
        nonlocal __class__

    class D:
        def f(self):
            nonlocal __class__
