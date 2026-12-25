from typing import Annotated as A, Literal as L


def one(mode: L["Deps"], marked: A[int, "Deps"], quoted: "L['Runtime']") -> None:
    pass
