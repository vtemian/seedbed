import collections.abc
from typing import Generic, Never, NoReturn

from other import Foo


class Unknown(Foo[None | int]):
    pass


class UnknownQuoted(Foo["None | int"]):
    pass


class Known(list[None | int]):
    pass


class KnownQuoted(collections.abc.Mapping["None | int", "None | str"]):
    pass


class Nested(Foo[list[None | int]]):
    pass


class Inner(list[Foo[None | int]]):
    pass


class Parameter(Generic[None | int]):
    pass


class Keyword(metaclass=Foo[None | int]):
    pass


class Local(Unknown[None | int], Known["None | int"]):
    pass


def later():
    class Deferred(Later[None | int]):
        pass

    return Deferred


from typing import List as Later
