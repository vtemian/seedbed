from typing import NamedTuple


class Point(NamedTuple):
    left: int


try:
    from pydantic import BaseSettings
except ImportError:
    from pydantic_settings import BaseSettings


class Settings(BaseSettings):
    debug: bool


try:
    from tomllib import Problem
except ImportError:
    pass


if Point:

    class Problem(KeyError):
        def tell(self) -> None:
            print(self)

else:

    class Fault(ValueError):
        def tell(self) -> None:
            print(self)


try:
    from logging import Handler
except ImportError:
    Handler = None


class Sink(Handler):
    def emit(self) -> None:
        print(self)


class SlowError(Exception):
    pass


class SlowerError(SlowError):
    def tell(self) -> None:
        print(self)


try:
    from _fast import SlowError
except ImportError:
    pass
