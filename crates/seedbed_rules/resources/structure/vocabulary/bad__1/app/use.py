OPEN = ["queued", "done"]
PAIR = ("failed", "cancelled")
SEEN = {"done", "queued"}
LABELS = {"queued": 1, "done": 2}
wide = [
    "done",
    "other",
    "cancelled",
]
from typing import Literal

State = Literal["queued", "done"]
