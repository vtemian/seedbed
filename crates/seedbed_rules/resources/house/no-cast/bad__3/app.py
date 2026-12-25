from typing import cast


class Box:
    def load(self, value: object) -> int:
        return cast(int, value)

    def save(self, value: object) -> int:
        return cast(int, value)
