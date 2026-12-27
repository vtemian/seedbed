"""Require lower median Rattle parse time and peak RSS on every project and order."""

import argparse
import json
import re
from collections import defaultdict
from pathlib import Path
from statistics import median

from projects import ORDERS, PROJECTS

REFERENCES = ("rust", "ruff")
METRICS = ("ns", "peak_kib")


def collect(reports):
    groups = defaultdict(dict)
    workloads = {}
    binaries = None
    drivers = None
    rounds = None
    orders = set()
    cpus = set()
    for report in reports:
        order, cpu = report["order"], report["cpu"]
        if type(cpu) is not int or cpu < 0 or type(report.get("seed", 0)) is not int:
            raise ValueError("invalid CPU or seed")
        if order not in ORDERS or (order == "shuffle") != ("seed" in report):
            raise ValueError("unexpected order or seed")
        orders.add(order)
        cpus.add(cpu)
        label = f"shuffle-{report['seed']}" if order == "shuffle" else order
        if cpu in groups[label]:
            raise ValueError(f"duplicate {label} on CPU {cpu}")

        hashes = report["sha256"]
        if binaries is None:
            binaries = hashes
            if (not {"rattle", *REFERENCES} <= hashes.keys()
                    or len(set(hashes.values())) != len(hashes)
                    or not all(re.fullmatch("[0-9a-f]{64}", h) for h in hashes.values())):
                raise ValueError("expected distinct Rattle, Rust and Ruff executables")
        if hashes != binaries or set(report["projects"]) != PROJECTS.keys():
            raise ValueError("executables or projects changed")
        for project, data in report["projects"].items():
            inputs = data["files"], data["bytes"], data["seedbed_tokens"], data["rejected"]
            if any(type(n) is not int or n <= 0 for n in inputs[:3]) or workloads.setdefault(project, inputs) != inputs:
                raise ValueError(f"{project} workload changed")
            samples = data["samples"]
            if drivers is None:
                # The optional compact row shares the Rattle executable.
                drivers = set(hashes)
                if "rattle-compact" in samples:
                    drivers.add("rattle-compact")
            if samples.keys() != drivers:
                raise ValueError(f"{project} missing or unexpected driver")
            for rows in samples.values():
                if rounds is None:
                    rounds = len(rows)
                if not rows or len(rows) != rounds or rounds % len(drivers):
                    raise ValueError("use equal rounds and complete driver rotations")
                if any(type(r[m]) is not int or r[m] <= 0 for r in rows for m in METRICS):
                    raise ValueError(f"{project} invalid measurement")
        groups[label][cpu] = report["projects"]

    if orders != set(ORDERS) or any(set(group) != cpus for group in groups.values()):
        raise ValueError("need every order and the same CPUs for every order and shuffle seed")
    return groups


def margins(groups):
    for order, group in groups.items():
        for project in PROJECTS:
            for metric in METRICS:
                medians = {
                    driver: median(row[metric] for batch in group.values()
                                   for row in batch[project]["samples"][driver])
                    for driver in ("rattle", *REFERENCES)
                }
                for reference in REFERENCES:
                    yield project, order, metric, reference, 1 - medians["rattle"] / medians[reference]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path, nargs="+", help="JSON reports from projects.py")
    args = parser.parse_args()
    try:
        groups = collect(json.loads(path.read_text()) for path in args.reports)
    except (ValueError, KeyError, TypeError, OSError) as exc:
        parser.error(str(exc))
    failed = 0
    for project, order, metric, reference, margin in margins(groups):
        if margin <= 0:
            failed += 1
            print(f"{project} {order} {metric} vs {reference} reduction {margin:+.2%}")
    total = len(PROJECTS) * len(groups) * len(METRICS) * len(REFERENCES)
    print(f"Rattle had lower medians in {total - failed}/{total} comparisons")
    return int(failed > 0)


if __name__ == "__main__":
    raise SystemExit(main())
