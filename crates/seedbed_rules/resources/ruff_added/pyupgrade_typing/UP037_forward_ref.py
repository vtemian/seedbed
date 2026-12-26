from __future__ import annotations

from typing import ForwardRef, List


def quoted(x: List[ForwardRef("CC")], y: List["CC"]): ...
