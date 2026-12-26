def a(x):
    if x:
        return
    return 1


def b(x):
    if x:
        return
    return None


def c(x):
    def inner():
        return 1

    if x:
        return


class D:
    def e(self, x):
        if x:
            return
        return self
