from app.features.shop.schemas import LIMIT

EMPTY = "the basket is empty"
TOO_LONG = f"a basket holds {LIMIT} rows"
label = "basket"
SHAPE: str
EMPTY += "!"
BUILD = lambda limit: f"at most {limit}"
FIRST = second = "x"
FIRST, LAST = "a", "b"


def too_many(limit: int) -> str:
    return f"at most {limit}"


class Texts:
    GONE = "gone"


print(EMPTY)


async def fetched() -> str:
    return "late"
