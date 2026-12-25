from pathlib import Path


class Door:
    def open(self):
        pass


def make():
    return Door()


def sync(path: Path):
    path.open()
    Path("a").open()


async def other(door: Door, unknown, items: list[Path]):
    door.open()
    unknown.open()
    unknown.path.open()
    make().open()
    items.open()
    Door().open()

    def inner(path: Path):
        return path.open()

    return inner
