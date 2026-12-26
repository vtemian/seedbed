import collections
from typing import NamedTuple, TypeAlias, TypedDict, TypeVar

from django.utils.module_loading import import_string


def stores(items, value):
    First, *Rest = items
    for Index in items:
        pass
    with value as Handle:
        pass
    Only: int
    Typed: int = 1
    Added += 1
    print(Walrus := 1)
    [Inner for Inner in items]
    [Kept := item for item in items]
    lambda: (Hidden := 1)
    match value:
        case [Head, *Tail]:
            pass
        case {"a": 1, **Others}:
            pass
        case Whole as Alias:
            pass
    type Name = int
    try:
        pass
    except ValueError as Error:
        pass
    Alias2: TypeAlias = int
    Var = TypeVar("Var")
    Shape = TypedDict("Shape", {})
    Point = collections.namedtuple("Point", [])
    Pair = NamedTuple("Pair", [])
    Model = apps.get_model("app.Model")
    Model = registry.apps.get_model("app", "Model")
    Other = get_model("app", "Model")
    Thing = import_string("a.b.Thing")
    Unrelated = factory().get_model("app", "Unrelated")
    self.Attribute = 1
    del Deleted


def declared():
    global Counter
    Counter = 1

    def inner():
        Counter = 2


def enclosing():
    Value = 1

    def inner():
        nonlocal Value
        Value = 2


class Holder:
    def method(self):
        Local = 1


Module = 1
