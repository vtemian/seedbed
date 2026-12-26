from typing import Optional, cast


def before():
    Optional["no"]
    cast("no", 1)
    late["A1"]
    gone["no"]


Optional["B1"]
cast("B2", 1)
Optional = dict()


def cast(a, b):
    return b


Optional["no"]
cast("no", 1)

from typing import ContextManager as gone
from typing import ContextManager as late

del gone

if late:
    from typing import Awaitable
else:
    from mymod import Awaitable
Awaitable["no"]

if late:
    from mymod import Coroutine
else:
    from typing import Coroutine
Coroutine["C1"]

try:
    from typing import NewType
except ImportError:
    from mymod import NewType
NewType("N", "no")

if late:
    list = 1
list["no"]
dict["C2"]
