import typing

from sqlalchemy import cast


def one(column, view: memoryview) -> None:
    cast(column, int)
    view.cast("B")
    sqlalchemy.cast(column, int)
    converters = map(typing.cast, [])
    print(converters, "cast(int, x)")
