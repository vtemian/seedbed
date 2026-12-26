def a(password="x", /, b=1, token="y", *args, secret="z", pwd=None, **kwargs):
    pass


def b(x, password, pwd="x"):
    pass


def c(*, password, token="x"):
    pass


async def d(password="x"):
    pass


lambda password="x": 1


class C:
    def e(self, password: str = "x"):
        pass


def f(password=""):
    pass


def g(password=b"x"):
    pass
