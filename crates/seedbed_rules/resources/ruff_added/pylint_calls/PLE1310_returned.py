from builtins import str


def g():
    def str() -> str:
        pass

    def f():
        str.rstrip("abab")
