from typing import Any


def one(job: dict, record: Any):
    return job["id"], record.get("x")
