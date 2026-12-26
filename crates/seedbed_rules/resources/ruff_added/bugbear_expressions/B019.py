import enum
import functools
from functools import cache, cached_property, lru_cache


class Base(enum.Enum):
    pass


class Outer:
    class Inner(Base):
        @cache
        def in_local_enum(self):
            pass

    @cache
    def plain(self):
        pass

    @functools.lru_cache(maxsize=1)
    async def called(self):
        pass

    if True:

        @cache
        @lru_cache
        def twice(self):
            pass

    @staticmethod
    @cache
    def static():
        pass

    @cache
    def __new__(cls):
        pass

    def method(self):
        @cache
        def nested():
            pass


class Derived(Outer.Inner):
    @cache
    def derived(self):
        pass


@cache
def function():
    pass
