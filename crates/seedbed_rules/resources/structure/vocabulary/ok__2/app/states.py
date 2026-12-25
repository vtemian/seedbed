from dataclasses import dataclass
from enum import Enum, IntEnum, StrEnum

from django.db import models


class Old(str, Enum):
    A = "alpha"
    B = "beta"


class Number(IntEnum):
    ONE = 1


class Record:
    C = "gamma"
    D = "delta"


class Word(StrEnum):
    _ignore_ = "epsilon zeta"
    EMPTY = ""

    def label(self):
        return "eta"


class Kind(models.TextChoices):
    TEXT = "text"


class Post(models.Model):
    title = models.CharField()
