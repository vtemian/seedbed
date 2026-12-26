import warnings

__MSG = "x"


def __make():
    return 1


class A:
    __own = 1

    def f(self):
        warnings.warn(__MSG)
        return __make()


class _:
    def f(self):
        return __MSG
