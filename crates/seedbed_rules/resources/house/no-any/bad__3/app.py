from typing import Any


class Box:
    def load(self, payload: Any) -> None:
        held: "Any" = payload

    def save(self, payload: Any) -> None:
        pass
