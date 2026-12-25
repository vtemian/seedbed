from app import Annotated, Literal as L
from typing import Literal, Annotated as A

one: Annotated[int, "Any"] = 1
two: L["Any"]
three: A["Any", "x"] = 1
four: "L['Any']"
