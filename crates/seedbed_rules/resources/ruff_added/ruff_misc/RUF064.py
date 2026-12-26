import dbm.gnu
import os
import pathlib
from os import chmod
from pathlib import Path

chmod("a", 644)
os.chmod("a", mode=0x1A4)
os.chmod("a", 0b1)
os.chmod("a", 000)
os.chmod("a", 0)
os.chmod("a", 0O644)
os.chmod("a", -1)
os.chmod("a", 1_000)
os.chmod("a", 99999999999999999999)
os.chmod("a", (644))
os.umask(22)
os.open("a", 0, 644)
os.makedirs("a", 755, parent_mode=700)
os.mkdir("a", parent_mode=700)
dbm.gnu.open("a", "c", 666)
Path("a").chmod(644)
pathlib.PosixPath("a").mkdir(755, parent_mode=700)
p = Path("a")
p.touch(644)
p.open(644)
with Path("b") as q:
    q.lchmod(644)
r: Path = Path("c")
r.mkdir(parent_mode=755)
Path.chmod(p, 644)


def run(path: Path):
    path.chmod(644)


later.chmod(644)
later = Path("d")
x: 'os.chmod("a", 644)'
