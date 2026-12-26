def __getattr__(name):
    pass


def __dir__():
    pass


def __custom__():
    pass


def __():
    pass


if True:

    def __inner__():
        pass


class Holder:
    def __anything__(self):
        pass

    def method(self):
        def __getattr__(name):
            pass

    def generic[T](self):
        def __other__[U]():
            pass


def __generic__[T]():
    pass
