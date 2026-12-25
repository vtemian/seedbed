from .typing import TYPE_CHECKING
from __future__ import division
from . import typing
from typing import *
from typing import cast
from elsewhere import TYPE_CHECKING as other
import annotations

q = typing.TYPE_CHECKING
getattr(t, "TYPE_CHECKING")
r = annotations
if TYPE_CHECKING:
    pass


class Settings:
    TYPE_CHECKING = True


Settings.TYPE_CHECKING
