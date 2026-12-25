from typing import Generic, Protocol, TypeVar

import typing_extensions as te

T = TypeVar("T")


class Reader(Protocol[T], Generic[T]):
    def read(self) -> T:
        return self.cached

    def close(self) -> None:
        raise ValueError("closed")

    def reset(self) -> None:
        pass
        pass

    def flush(self) -> None:
        "Flush."
        self.done = True


class Buffered(Reader[bytes]):
    def fill(self) -> None:
        self.size = 1


class Late(te.Protocol):
    async def wait(self) -> None:
        await self.other()
