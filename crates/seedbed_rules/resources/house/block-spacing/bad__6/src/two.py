class A:
    def go(self, x):
        x()
        if x:
            pass

    def stop(self, x):
        x()
        if x:
            pass


def outer(y):
    def inner():
        while y:
            pass
        y()

    def other():
        while y:
            pass
        y()

    return inner, other


for a in b:
    pass
c = 1
