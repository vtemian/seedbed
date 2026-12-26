import typing
from typing import TypedDict


class Plain(TypedDict):
    pass


class Child(Plain, extra_items="A1"):
    pass


class Grandchild(Child, extra_items="A2"):
    pass


Functional = TypedDict("Functional", {})
Annotated: type = TypedDict("Annotated", {})


class FromCall(Functional, extra_items="B1"):
    pass


class FromAnnotated(Annotated, extra_items="B2"):
    pass


class Outer:
    class Inner(typing.TypedDict):
        pass


class FromInner(Outer.Inner, extra_items="C1"):
    pass


class Generic(TypedDict[int], extra_items="C2"):
    pass


class GenericChild(Plain[int], extra_items="C3"):
    pass


Alias = Plain


class FromAlias(Alias, extra_items="no"):
    pass


class Other(dict, extra_items="no"):
    pass


class OtherChild(Other, extra_items="no"):
    pass
