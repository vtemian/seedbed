from dataclasses import dataclass

from somewhere import Base


class Service:
    class Meta:
        abstract = True


class Schema(Base):
    class Meta:
        def describe(self) -> str:
            return "schema"


class Child(Base):
    class Meta(Base.Meta):
        class Meta:
            pass


class Holder(Base):
    @dataclass
    class Meta:
        def describe(self) -> str:
            return "holder"
