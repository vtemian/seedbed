"""Module."""


class C:
    """Class."""

    field: int = 1
    """Attribute."""

    def m(self):
        "Method."

    async def a(self):
        r'''Async.'''
        return 1


def f():
    x = 1
    "trailing"
    return x
