from enum import StrEnum


class JobState(StrEnum):
    QUEUED = "queued"
    DONE = "done"


OPEN = ["queued", "done"]


def is_done(state):
    return state == "done"
