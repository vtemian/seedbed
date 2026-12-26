import threading
from threading import Lock

with a, Lock():
    pass
with Lock(), a(), Lock():
    pass
with Lock(), Lock() as b:
    pass


async def f():
    async with Lock():
        pass


with threading.Event():
    pass
with threading.Lock:
    pass

try:
    from other import Guard
except ImportError:
    from threading import Lock as Guard

with Guard():
    pass

try:
    from threading import Lock as Other
except ImportError:
    Other = None

with Other():
    pass
