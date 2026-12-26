from typing import TYPE_CHECKING, cast
import typing

if TYPE_CHECKING:
    import a
    import b
    import c
    import d
    import e
    import f
    import g
    import h
    import i
    import j.k
    from m import n as o
    import p
    import q
    import dataclasses
    from dataclasses import InitVar

__all__ = ["a"]


def use(x: b) -> c:
    y: d
    return isinstance(x, e)


z: typing.TypeAlias = g
w = cast("h", 1)
v = cast(i, 1)
j.k.thing
o
p: p = 1


if typing.TYPE_CHECKING:
    pass
else:
    import r

r


def scoped():
    if TYPE_CHECKING:
        import s
    s


class L:
    if TYPE_CHECKING:
        import t
    t


if 0:
    pass
elif TYPE_CHECKING:
    import u

u


@dataclasses.dataclass
class LateClassVar:
    shared: ClassVar[int] = 0


if TYPE_CHECKING:
    from typing import ClassVar
