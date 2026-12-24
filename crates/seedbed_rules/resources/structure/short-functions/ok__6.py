from typing import TYPE_CHECKING

try:
    from speedups import _fast
except ImportError:
    def _fast():
        return None


def _late():
    return 1


try:
    from speedups import _late
except ImportError:
    pass


if TYPE_CHECKING:
    def either():
        return 1
else:
    def either():
        return 2


chosen = None
if not chosen:
    def chosen():
        return 3


def rebound():
    return 4


def configure(value):
    global rebound
    rebound = value
    print(value)
    print(value)


def outer():
    try:
        from speedups import inner
    except ImportError:
        def inner():
            return 5

    value = inner()
    print(value)
    return value


_fast()
_late()
either()
chosen()
rebound()
configure(1)
outer()
outer()
