from dataclasses import dataclass
from enum import Enum
from typing import Protocol

from django.db import models


@dataclass
class Point:
    color = "red"


class Color(Enum):
    RED = 1


class Sized(Protocol):
    size: int


class Box(Sized):
    width: int = 1


class Model:
    pass


class Local(Model):
    height = 1


class Entry(models.Model):
    title = models.CharField(choices=[1 for choice in (1,)])

    def save(self):
        depth: int = 1


print(Point, Color, Box, Local, Entry, Entry.save)
