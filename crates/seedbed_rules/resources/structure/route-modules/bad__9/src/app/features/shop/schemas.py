from pydantic import BaseModel

FIRST, SECOND = lambda: 1, lambda: 2
PAIR = (1, [lambda: 2])


class Basket(BaseModel):
    clean = lambda self: 1
    hooks: dict = {"a": lambda: 2}

    class Inner:
        LEFT, RIGHT = 1, lambda: 2


if Basket:
    class Other:
        pick = None or (lambda: 1)
