from functools import lru_cache


@lru_cache()
def first():
    pass


@lru_cache(maxsize=None)
def second():
    pass


lru_cache = 1


@lru_cache()
def third():
    pass
