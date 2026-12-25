class A:
    def go(self, x):
        if x:
            return 1
        x = 2

    def stop(self, x):
        if x:
            return 1
        x = 3


def outer(x):
    def inner():
        if x:
            return 1
        pass

    if x:
        return 2
    inner()


def last():
    return 1
z = 3
