from typing import Union


def find_user() -> int:
    return 1


async def find_row() -> "list[int | None]":
    return []


def _find_item() -> Union[int, str]:
    return 1


def find_word() -> "not a type":
    return ""
