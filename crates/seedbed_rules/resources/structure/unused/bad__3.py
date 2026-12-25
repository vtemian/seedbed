from typing import Annotated, Literal, TypeVar, cast


class Second:
    pass


class Word:
    pass


class Note:
    pass


class Titled:
    pass


class Plain:
    pass


def read(value: Literal["Word"], other: Annotated[int, "Note"]):
    print(value, other, "Plain")
    return cast("int", "Second")


read(TypeVar("Titled", bound=int), 1)
