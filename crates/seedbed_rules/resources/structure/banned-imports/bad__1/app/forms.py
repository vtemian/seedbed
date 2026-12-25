from __future__ import annotations

import typing
import typing as t
import typing_extensions
from typing import TYPE_CHECKING
from typing_extensions import TYPE_CHECKING as CHECKING

if TYPE_CHECKING:
    pass

if typing.TYPE_CHECKING:
    pass

x = t.TYPE_CHECKING
y = CHECKING
z: "typing.TYPE_CHECKING"
typing.TYPE_CHECKING = False
del typing_extensions.TYPE_CHECKING


def f():
    from typing import TYPE_CHECKING

    return TYPE_CHECKING
