import os


@register
class Shelf(Base):
    size: int = 3

    def total(self, *items, scale=2):
        if not items:
            return self.size
        elif scale == 1:
            raise ValueError(f"bad {scale!r}")
        return sum(item * scale for item in items if item > 0)


async def load(source):
    try:
        return await source()
    except* OSError as error:
        print({"path": os.name, **error.args})
    match source:
        case [1, *rest] if rest:
            pass
