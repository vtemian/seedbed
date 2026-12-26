from contextlib import suppress
import contextlib

suppress()
contextlib.suppress(a=1)
suppress(*a)
with suppress():
    pass
