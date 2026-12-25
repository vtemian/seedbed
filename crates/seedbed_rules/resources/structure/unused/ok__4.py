import dataclasses as d
from typing import NamedTuple, NotRequired, Protocol, TypedDict

import sqlmodel
from django.contrib import admin
from django.db import models
from django.db.models import TextChoices
from pydantic import BaseModel as Base
from sqlalchemy.orm import DeclarativeBase


@d.dataclass(frozen=True)
class Point:
    first: int
    second: int = d.field(default=1)


class Pair(NamedTuple):
    third: int


class Options(TypedDict, total=False):
    fourth: NotRequired[int]


class More(Options):
    fifth: int


class Sized(Protocol):
    sixth: int


class Wire(Base):
    model_config = {}
    seventh: int


class Child(Wire):
    eighth: int = 1


class Table(sqlmodel.SQLModel):
    ninth: int


class Declared(DeclarativeBase):
    type_annotation_map = {}


class Entry(models.Model):
    tenth = models.CharField()
    eleventh, twelfth = models.CharField(), models.CharField()


class State(TextChoices):
    THIRTEENTH = "a"


class EntryAdmin(admin.ModelAdmin):
    list_display = ("tenth",)


def read(options: Options):
    return options["fourth"]


print(Point, Pair, More, Sized, Child, Table, Declared, Entry, State, EntryAdmin, read)
