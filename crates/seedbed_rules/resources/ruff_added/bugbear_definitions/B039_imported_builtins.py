import builtins
from builtins import tuple
from contextvars import ContextVar

a = ContextVar("a", default=tuple())
b = ContextVar("b", default=builtins.frozenset())
c = ContextVar("c", default=frozenset())
d = ContextVar("d", default=builtins.list())
