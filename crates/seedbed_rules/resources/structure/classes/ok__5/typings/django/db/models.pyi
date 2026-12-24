from typing import Protocol

class Model(Protocol):
    def save(self) -> None: ...
