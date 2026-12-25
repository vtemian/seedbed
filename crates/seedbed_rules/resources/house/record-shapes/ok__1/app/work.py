from dataclasses import dataclass
from typing import Any


@dataclass
class Job:
    ident: str


def one(job: Job, record: "Job | None", jobs: dict[str, Job]) -> None:
    jobs["abc"] = job
    jobs.get("abc")
    job.ident.upper()


def two(jobs: list[Job], other: dict, payload: Any) -> None:
    other["key"]
    payload.get("key")
    jobs[0]


def three(job: list[dict]) -> None:
    pass


INDEX = 0


def by_position(job: Job, record: Job, n: int) -> None:
    job[0]
    job[-1]
    job[1:3]
    job[::2]
    job[n]
    job[INDEX]
    job[b"raw"]
    job[job.ident]
    job["a", "b"]
    record[n + 1]
    for key in ("a",):
        record[key]


self_job: dict = {}
