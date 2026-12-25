from enum import StrEnum, auto


class JobState(StrEnum):
    QUEUED = "queued"
    DONE = "done"
    FAILED = auto()
    CANCELLED: str = "cancelled"
