from typing import Optional, Union
import typing


def get_user() -> Optional[int]:
    return None


async def fetch_user() -> int | None:
    return None


def _get_row() -> typing.Union[int, None]:
    return None


def get_name() -> "str | None":
    return None


class Store:
    @property
    def get_item(self) -> str | None | int:
        return None

    def fetch_item(self) -> "Optional['Item']":
        return None
