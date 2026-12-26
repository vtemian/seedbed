from typing import Annotated, ForwardRef, NamedTuple, TypedDict

x: ForwardRef("Missing1")
Pair = NamedTuple("Pair", [("first", "Missing2")])
Record = TypedDict("Record", {"second": "Missing3"})


def rebinding():
    value = 1

    def drop():
        nonlocal value
        del value

    return drop


def creating():
    global made
    made = 1


def removing():
    global made
    del made


print(made)


def annotated():
    local: int
    print(local)


try:
    Missing4
except NameError:
    pass
