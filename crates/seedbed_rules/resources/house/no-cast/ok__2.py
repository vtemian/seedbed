from typing import cast


def cast_all(cast) -> None:
    cast(int, 1)


class Box:
    def cast(self, value):
        return self.cast(value)


def two():
    def cast(kind, value):
        return value

    return cast(int, 1)
