from collections.abc import Mapping
from typing import Generic, TypeVar

T = TypeVar("T")


class Service:
    def run(self) -> None:
        return None


class Old(object):
    pass


class Text(str):
    pass


class Box(Generic[T]):
    value: T


class Modern[Item]:
    value: Item


class Headers(Mapping[str, str]):
    pass


class Model:
    pass


class Order(Model):
    pass


class Keyed(type):
    pass


class Pair(namedtuple("Pair", "left right")):
    pass


@decorated
class Décor:
    pass


def build():
    class Inner:
        pass

    return Inner


class Outer(Exception):
    class Nested:
        pass
