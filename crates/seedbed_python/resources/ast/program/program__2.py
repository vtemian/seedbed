import functools


def decorator(func):
    @functools.wraps(func)
    def wrapper(*args, **kwargs):
        return func(*args, **kwargs)
    return wrapper


@decorator
def one():
    return 1


@decorator
@functools.lru_cache(maxsize=None)
def two(n):
    if n < 2:
        return n
    return two(n - 1) + two(n - 2)


def outer():
    def middle():
        class Inner:
            def method(self):
                def deepest():
                    return 1
                return deepest()
        return Inner
    return middle
