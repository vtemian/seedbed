import dataclasses
from dataclasses import dataclass
import attr


@dataclass(frozen=True)
class A:
    def __post_init__(self, a=1, /, b=2, *args, c=3, d, **kwargs):
        pass


@other
@dataclasses.dataclass
class B:
    if True:
        async def __post_init__(self, a=(1)):
            pass


@attr.s
@dataclass
class C:
    def __post_init__(self, a=1):
        pass


class D:
    def __post_init__(self, a=1):
        pass


@dataclass
class E:
    def method(self):
        def __post_init__(self, a=1):
            pass
