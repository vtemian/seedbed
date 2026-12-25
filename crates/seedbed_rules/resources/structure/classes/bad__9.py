import attrs
from pydantic import RootModel


class Names(RootModel[list[str]]):
    def first(self):
        return self.root[0]


@attrs.define
class Point:
    left: int
