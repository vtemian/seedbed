from typing import Annotated

quoted: "Annotated[int, f'a']"
argument: Annotated[int, "Annotated[int, f'b', f'{quoted}']"]
escaped: Annotated[int, "Annotated[int, f\"c\"]"]

"a" f"b" "c" f"d"
f"a" f"{quoted}"
f"" ""
f"{quoted:>10}"
f"{quoted:{f'e'}}"
f"{f'f'}"
f"{quoted=}"
(
    "g"
    f"""h
i"""
)
