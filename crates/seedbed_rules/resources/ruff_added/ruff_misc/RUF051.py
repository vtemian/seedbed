import typing
from typing import Dict

module: dict = {}
other = dict()
key = "k"


def run(plain: dict, typed: Dict[str, int], aliased: typing.Dict, listed: list, **kwargs):
    if key in plain:
        del plain[key]
    if key in typed:
        del typed[key]
    if key in aliased:
        del aliased[key]
    if key in kwargs:
        del kwargs[key]
    if key in listed:
        del listed[key]
    if "a" "b" in module:
        del module["ab"]
    if b"a" in module:
        del module[b"a"]
    if 1.5 in other:
        del other[1.50]
    if 1 in other:
        del other[1.0]
    if 0x1 in other:
        del other[1]
    if 2j in other:
        del other[2j]
    if True in other:
        del other[False]
    if None in other:
        del other[None]
    if key not in other:
        del other[key]
    if key in other:
        del other[key]
    elif key in module:
        del module[key]
    if key:
        pass
    elif key in module:
        del module[key]
    if key in other:
        del other[key]
    else:
        pass
    if key in other:
        del other[key], other[key]
    if f"a" in other:
        del other[f"a"]


rebound = {}
rebound = {}
if key in rebound:
    del rebound[key]

if key in later:
    del later[key]
later = {}

if (walrus := {}) and key in walrus:
    pass
if key in walrus:
    del walrus[key]

literal = {"a": 1}
comprehension = {k: k for k in "ab"}
if key in literal:
    del literal[key]
if key in comprehension:
    del comprehension[key]
