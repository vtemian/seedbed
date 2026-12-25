from typing import Annotated, Literal, TypeAliasType
from typing import Any as Any

word = "Any"
print("Any", "list[Any]")
mode: Literal["Any"] = "Any"
modes: Literal["a", "Any"]
quoted: "Literal['Any']"
marked: Annotated[int, "Any"] = 1
remarked: "Annotated[int, 'Any']" = 1
Pair = TypeAliasType("Any", int)
keys = {"Any": 1}
note: str = "Any"
shown = f"{'Any'}"
prose: "Any value at all"
other: "Anything"
Anything = 1


def one(flag="Any") -> None:
    raise ValueError("Any")
Wide = TypeAliasType(name="Any", value=int, type_params=("Any",))
