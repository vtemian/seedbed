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


self_job: dict = {}
