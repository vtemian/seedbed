from typing import Annotated

from pydantic import AfterValidator, BaseModel, Field

Name = Annotated[str, AfterValidator(lambda value: value.strip())]
FIRST, SECOND = sorted(["b", "a"], key=lambda value: value)


class Basket(BaseModel):
    rows: list[int] = Field(default_factory=lambda: [])
    name: str = Field(default="", alias_generator=lambda value: value)
    order = tuple(sorted([2, 1], key=lambda value: -value))
