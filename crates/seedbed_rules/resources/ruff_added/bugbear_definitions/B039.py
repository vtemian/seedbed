import collections
import datetime
from contextvars import ContextVar
from typing import Any

ContextVar("a", default=[])
ContextVar[dict]("a", default=collections.defaultdict[int](int))
ContextVar("a", default=int())
ContextVar("a", default=datetime.date())
ContextVar("a", default=frozenset())
ContextVar("a", default=collections.deque())
ContextVar("a", default=local_call())
ContextVar("a", default=(1, []))
ContextVar("a", default=(lambda: 1)())
ContextVar("a", default=None)
x: "ContextVar('b', default={})" = 1
import builtins
ContextVar("a", default=builtins.int())
ContextVar("a", default=builtins.list())
