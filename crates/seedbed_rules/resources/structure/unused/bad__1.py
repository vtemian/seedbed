import json
from os import path as place, sep

LIMIT = 3


class Ledger:
    total: int

    def __init__(self, amount):
        self.balance = 0

    def close(self, reason):
        return 1

    @property
    def size(self):
        return 2

    @staticmethod
    def build():
        return 3


def run(first, *rest, last=1, **extra):
    for item in (1, 2):
        pass
    with open("a") as handle:
        pass
    if (found := 3):
        pass
    left, (right, *others) = 1, (2, 3)
    return [1 for entry in (1,)]


async def wait():
    return lambda key: 1
