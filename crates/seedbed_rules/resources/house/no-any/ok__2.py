import typing as t
import typing_extensions as te
from typing import Annotated as A, Literal as L
from typing_extensions import Annotated as B, Literal as M

one: L["Any"] = "Any"
two: A[int, "Any"] = 1
three: M["a", "Any"]
four: B[int, "Any"] = 1
five: t.Literal["Any"]
six: te.Annotated[int, "Any"]
seven: "L['Any']"
eight: "A[int, 'Any']" = 1
nine: list["L['Any']"]
ten: "list[A[int, 'Any']]"


def run(mode: L["Any"]) -> A[str, "Any"]:
    return mode
T = ForwardRef("L['Any']")
U = TypeAdapter("list[A[int, 'Any']]")
