import builtins
import pathlib
from pathlib import Path
from typing import Optional

import time


class Store:
    path: Path

    def __init__(self, root):
        self.cache: pathlib.Path = root
        self.made = Path(root)

    async def read(self):
        self.path.open()
        self.cache.open("w")
        self.made.open()


class Holder:
    target: Path | None


async def direct(name):
    Path(name).open()
    pathlib.Path("a", name).open("rb")
    (Path("a") / name / "b").open()
    Path.open(name)


async def typed(source: Path, maybe: Optional[Path], quoted: "Path", holder: Holder):
    source.open()
    maybe.open()
    quoted.open()
    holder.target.open()


async def assigned(name):
    target = Path(name)
    target.open()
    later: Path
    later = make()
    with later.open() as handle:
        return handle
