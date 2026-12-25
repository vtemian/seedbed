import contextlib
from typing import TYPE_CHECKING

try:
    from speedups import _fast
except ImportError:
    def _fast():
        return None


def _late():
    return None


try:
    from speedups import _late
except ImportError:
    pass


if TYPE_CHECKING:
    from stubs import typed
else:
    def typed(value):
        return value


if TYPE_CHECKING:
    def either():
        return 1
else:
    def either():
        return 2


with contextlib.suppress(ImportError):
    def covered():
        return 1

    from speedups import covered


chosen = None
if not chosen:
    def chosen():
        return 3


def rebound():
    return 4


def configure(value):
    global rebound
    rebound = value


class Codec:
    try:
        from speedups import encode
    except ImportError:
        def encode(self, value):
            return value


def with_parameter(callback=None):
    if callback is None:
        def callback():
            return 5
    callback()
    print(callback)


_fast(), _late(), typed(1), either(), covered(), chosen(), rebound(), with_parameter()
