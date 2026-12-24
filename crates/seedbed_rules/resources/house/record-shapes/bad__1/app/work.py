import typing as t
from collections.abc import Mapping
from typing import Any as Loose


def one(job: dict, *, record: Mapping[str, int]) -> None:
    pass


def two(job: t.Any, record: Loose = None):
    pass


async def three(job: "dict[str, object]", record: None | t.MutableMapping):
    pass


def four(jobs: list[dict], record: t.Optional["Any"]):
    pass


def five(jobs: dict[str, dict], record: t.Annotated[dict, 1]):
    pass


def six(job):
    record: dict = job["id"]
    job["state"] = record.get("x")
    return job.get("kind")


class Holder:
    job: Mapping
