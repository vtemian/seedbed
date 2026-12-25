from typing import TYPE_CHECKING

from pydantic import BaseModel, field_validator

LIMIT = 3


class Basket(BaseModel):
    rows: list[int]

    @field_validator("rows")
    @classmethod
    def short(cls, rows):
        def fits(row):
            return row < LIMIT

        return [row for row in rows if fits(row)]


def total(basket: Basket) -> int:
    def inner():
        return 0

    return sum(basket.rows) + inner()


async def load() -> Basket:
    return Basket(rows=[])


if not TYPE_CHECKING:
    def hidden():
        return None

clean = lambda text: text.strip()
