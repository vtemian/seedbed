import dataclasses
from dataclasses import dataclass, field
from typing import NewType, ClassVar, Final
import attr
import attrs
from fractions import Fraction

Id = NewType("Id", int)


def make():
    return []


class Descriptor:
    def __get__(self, instance, owner):
        return 1


class Plain:
    class Inner:
        pass


@dataclass(frozen=True)
class Frozen:
    pass


@attrs.frozen
class AlsoFrozen:
    pass


@dataclass(frozen=False)
class Thawed:
    pass


@dataclass
class A:
    a: int = make()
    b: int = Id(1)
    c: Descriptor = Descriptor()
    d: object = Plain.Inner()
    e: object = Frozen()
    f: object = AlsoFrozen()
    g: object = Thawed()
    h: list = field(default_factory=list)
    i: ClassVar = make()
    j: Final = make()
    k: int = int(1)
    m: Fraction = Fraction(1)
    n = make()
    o: "list" = make()
    p: list = []
    q: ClassVar[list] = []


@attr.s
class B:
    a: int = make()


@attr.s(auto_attribs=True)
class C:
    a: int = make()
    b: int = attr.ib(default=1)
    c: list = []


@attr.define
class D:
    x = make()


@attrs.define
class E:
    a: int = make()
    b: int = attrs.field(default=1)


@attr.define(auto_attribs=unknown)
class F:
    a: int = make()


def inside():
    class Local:
        def __set__(self, instance, value):
            pass

    @dataclass(frozen=True)
    class Cold:
        pass

    @dataclass
    class G:
        a: object = Local()
        b: object = Cold()


class Outer:
    class Nested:
        def __get__(self, instance, owner):
            return 1

    @dataclass(frozen=True)
    class Held:
        pass

    @dataclass
    class H:
        a: object = Nested()
        b: object = Held()

    c = 1
