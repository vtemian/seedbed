from collections import deque
import collections

deque([])
deque((), 1)
deque(iterable=[], maxlen=1)
deque(maxlen=1, iterable={})
deque(set(), maxlen=1)
deque(set([]))
deque(frozenset())
deque(f"")
deque(f"{''}")
deque(f"{''!r}")
deque(f"" "")
deque(f"{f''}")
deque("" "")
deque(rb"")
deque(*[], 1)
deque([], 1, 2)
deque([], **kwargs)
x: "deque([])"
x: "list[collections.deque(list())]"
