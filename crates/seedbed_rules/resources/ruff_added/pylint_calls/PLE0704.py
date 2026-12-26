raise
raise ValueError


def f():
    raise


try:
    pass
except ValueError:
    raise


class A:
    def __exit__(self, *args):
        raise

    @staticmethod
    def __exit__(*args):
        raise

    @classmethod
    def __exit__(cls):
        raise


class B:
    def __exit__(self):
        def inner():
            raise

        class Inner:
            raise

        if True:
            raise


def __exit__():
    raise
