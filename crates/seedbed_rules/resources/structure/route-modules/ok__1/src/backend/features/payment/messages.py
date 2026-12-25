from functools import cache

from backend.features.payment.schemas import MAX_NAME

NOT_SET_UP = "payments are not set up"
TOO_LONG = f"a name holds {MAX_NAME:,} characters"
PROBLEMS = {
    "name": TOO_LONG,
}
KEYS: str = ", ".join(PROBLEMS)


def too_many(count: int) -> str:
    return f"a basket holds {MAX_NAME} rows, not {count}"


@cache
def greeting(name: str) -> str:
    return f"hello {name}"
