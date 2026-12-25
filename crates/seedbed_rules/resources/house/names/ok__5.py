from typing import Optional, Union


def get_user() -> int:
    return 1


def fetch_rows() -> list[int | None]:
    return []


def get_bare():
    return None


def get_nothing() -> None:
    return None


def find_nothing() -> None:
    return None


def get_text() -> "int | 'None'":
    return 1


def find_bare():
    return 1


def find_user() -> Optional[int]:
    return None


def find_row() -> "int | None":
    return None


def find_item() -> Union[None, int]:
    return None


def load_row() -> int | None:
    return None


def getter() -> int | None:
    return None
