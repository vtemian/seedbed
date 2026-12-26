import builtins
import collections
from collections import deque

dict.fromkeys("ab", [])
builtins.dict.fromkeys("ab", value=[])
dict.fromkeys("ab", (yield))
dict.fromkeys("ab", ([]))
dict.fromkeys("ab", deque())
dict.fromkeys("ab", collections.defaultdict[int](list))
dict.fromkeys("ab", bytearray())
x: "dict.fromkeys('ab', [])"
x: "dict.fromkeys('ab', set())"
dict.fromkeys("ab", later())
dict.fromkeys("ab", made := [])
dict[str, int].fromkeys("ab", [])
dict.fromkeys(*"ab", [])

from collections import Counter as later
