from __future__ import annotations

import csv
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GRAMMAR = Path("crates/seedbed_typescript/grammar")
STAGES = ("spec", "functions", "proofs")
FILES = ("manifest.tsv", "sources.tsv", *(f"pending_{stage}.txt" for stage in STAGES))


@dataclass
class Snapshot:
    modes: dict[str, set[str]]
    sources: dict[str, str]
    pending: dict[str, list[str]]


def snapshot(files: dict[str, str]) -> Snapshot:
    manifest = csv.DictReader(files["manifest.tsv"].splitlines(), delimiter="\t")
    sources = csv.DictReader(files["sources.tsv"].splitlines(), delimiter="\t")
    return Snapshot(
        {row["id"]: set(row["modes"].split(",")) for row in manifest},
        {row["source"]: row["id"] for row in sources},
        {
            stage: files[f"pending_{stage}.txt"].splitlines()
            for stage in STAGES
            if f"pending_{stage}.txt" in files
        },
    )


def baseline(root: Path, ref: str = "HEAD") -> Snapshot | None:
    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=root, text=True)

    paths = git("ls-tree", "-r", "--name-only", ref, "--", str(GRAMMAR)).splitlines()
    if not paths:
        return None
    files = {name: git("show", f"{ref}:{GRAMMAR / name}") for name in FILES if str(GRAMMAR / name) in paths}
    previous = snapshot(files)
    if previous.pending and set(previous.pending) != set(STAGES):
        raise ValueError(f"Incomplete pending lists in {ref}")
    return previous


def check(current: Snapshot, completed: dict[str, set[str]], prior: Snapshot | None = None) -> list[str]:
    errors = []
    available = set(current.modes)
    for stage in STAGES:
        done = completed[stage]
        for key in sorted(done - available):
            errors.append(f"{stage} has no prerequisite for {key}")
        available = done
        if stage not in current.pending:
            errors.append(f"Missing pending_{stage}.txt")
            continue
        entries = current.pending[stage]
        expected = current.modes.keys() - done
        for key, count in Counter(entries).items():
            if count > 1:
                errors.append(f"Duplicate pending {stage} entry {key}")
            if key not in expected:
                errors.append(f"Unknown or completed {stage} entry {key}")
        for key in sorted(expected.difference(entries)):
            errors.append(f"Missing pending {stage} entry {key}")
        if prior and prior.pending:
            previously_done = set(prior.modes).difference(prior.pending[stage])
            for key in sorted(previously_done.intersection(entries)):
                errors.append(f"Reopened {stage} entry {key}")
    if prior:
        for key, modes in prior.modes.items():
            if not modes <= current.modes.get(key, set()):
                errors.append(f"Lost alternative or mode for {key}")
        for source, key in prior.sources.items():
            if current.sources.get(source) != key:
                errors.append(f"Lost source mapping {source} to {key}")
    return errors


def main() -> int:
    folder = ROOT / GRAMMAR
    current = snapshot({name: (folder / name).read_text() for name in FILES})
    completed = {stage: set() for stage in STAGES}
    errors = check(current, completed, baseline(ROOT))
    for error in errors:
        print(error, file=sys.stderr)
    if not errors:
        counts = ", ".join(f"{len(current.pending[stage])} {stage}" for stage in STAGES)
        print(f"Pending TypeScript alternatives — {counts}")
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
