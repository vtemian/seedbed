from typing import Protocol


def publish() -> None:
    global Reader, Buffered

    class Reader(Protocol):
        size: int

    class Buffered(Reader):
        pass


class Cached(Reader):
    pass
