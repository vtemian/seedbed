import builtins
import io
import pathlib
from pathlib import Path

name = "file"
open(name, "r" "w")
open(name, f"rw")
open(name, b"zz")
open(*name, "zz")
open(name, *name, "zz")
open(name, *name, mode="zz")
open(mode="zz", file=name)
open(name, "")
open(name, "U+")
open(name, "rt")
open(name, "rbt")
builtins.open(name, "zz")
io.open(name, "zz")
Path(name).open("zz")
pathlib.Path(name).open(buffering=1, mode="zz")
Path(name).open(name, "zz")
Path.open(name, "zz")
x: "open(name, 'zz')"


def shadowed():
    open = print
    open(name, "zz")


from os import *

open(name, "zz")
