from __future__ import annotations

import re
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
RULES = ROOT / "crates" / "seedbed_rules"
INVENTORY = RULES / "inventory.tsv"
PENDING = RULES / "pending.txt"
SEEDBED = ROOT / "target" / "debug" / "seedbed"
HEADER = ["name", "origin", "group", "batch"]
DROPPED = ROOT / "tools" / "rules" / "ruff_dropped.tsv"
VENDORED = RULES / "resources" / "ruff"
ADDED = RULES / "resources" / "ruff_added"
MARKER = re.compile(r"\[[0-9]{2}\]")
SHAPE = re.compile(r"[a-z][a-z0-9]*(-[a-z0-9]+)*\t(house|(ruff|pylint) [A-Z]+[0-9]+)\t[a-z][a-z0-9_]*\t[0-9]{2}")
COLUMNS = re.compile(r" {2,}")


@dataclass(frozen=True)
class Row:
    name: str
    origin: str
    group: str
    batch: str


def shown(path: Path) -> str:
    return str(path.relative_to(ROOT))


def lines_of(path: Path) -> list[str]:
    return [line for line in path.read_text().splitlines() if line.strip() and MARKER.fullmatch(line) is None]


def inventory() -> tuple[list[Row], list[str]]:
    header, *lines = lines_of(INVENTORY)
    if header.split("\t") != HEADER:
        return [], [f"{shown(INVENTORY)}: the first line is not {', '.join(HEADER)}"]
    wrong = [f"{shown(INVENTORY)}: not a row: {line!r}" for line in lines if SHAPE.fullmatch(line) is None]
    return [Row(*line.split("\t")) for line in lines if SHAPE.fullmatch(line)], wrong


def registered() -> dict[str, str]:
    done = subprocess.run([SEEDBED, "list"], capture_output=True, text=True, check=True)
    columns = [COLUMNS.split(line, maxsplit=2) for line in done.stdout.splitlines()]
    return {name: origin for name, origin, _ in columns}


def check_repeated(names: list[str], path: Path) -> list[str]:
    return [f"{shown(path)}: `{name}` is listed {count} times" for name, count in Counter(names).items() if count > 1]


def check_written(row: Row, rules: dict[str, str], waiting: set[str]) -> list[str]:
    if row.name not in rules:
        fault = f"{shown(INVENTORY)}: `{row.name}` is not registered and is not listed as pending"
        return [] if row.name in waiting else [fault]
    rows = []
    if row.name in waiting:
        rows.append(f"{shown(PENDING)}: `{row.name}` is registered: remove it from this file")
    if rules[row.name] != row.origin:
        rows.append(f"{shown(INVENTORY)}: `{row.name}` is from {row.origin}, registered as {rules[row.name]}")
    return rows + check_fixtures(row)


def git(*arguments: str) -> subprocess.CompletedProcess[str]:
    done = subprocess.run(["git", *arguments], cwd=ROOT, capture_output=True, text=True)
    if done.returncode not in (0, 1):
        raise SystemExit(f"git {' '.join(arguments)}: exit {done.returncode}\n{done.stderr}")
    return done


def committed(path: Path) -> list[str] | None:
    if git("rev-parse", "--verify", "--quiet", "HEAD").returncode:
        return None
    if not git("ls-tree", "--name-only", "HEAD", "--", shown(path)).stdout:
        return None
    return [line for line in git("show", f"HEAD:{shown(path)}").stdout.splitlines() if line.strip()]


def dropped() -> set[str]:
    return {f"ruff {line.split(chr(9))[0]}" for line in DROPPED.read_text().splitlines()[1:]}


def check_history(names: list[str], waiting: list[str]) -> list[str]:
    before = committed(INVENTORY)
    if before is None:
        return []
    known = {line.split("\t")[0] for line in before[1:]}
    listed = committed(PENDING)
    added = set() if listed is None else (set(waiting) - set(listed)) & known
    gone = [f"{shown(INVENTORY)}: `{name}` was in the inventory at HEAD and is gone" for name in known - set(names)]
    back = [f"{shown(PENDING)}: `{name}` was not pending at HEAD: names only leave this file" for name in added]
    return sorted(gone) + sorted(back)


def vendored() -> dict[str, list[str]]:
    found: dict[str, list[str]] = {}
    for line in (VENDORED / "fixtures.tsv").read_text().splitlines()[1:]:
        code, path = line.split("\t")
        found.setdefault(code, []).append(path)
    return found


def check_vendored(row: Row) -> list[str]:
    code = row.origin.removeprefix("ruff ")
    listed = vendored().get(code, [])
    missing = [path for path in listed if not (VENDORED / path).is_file()]
    if missing:
        return [f"{shown(VENDORED / path)}: listed for {code} in fixtures.tsv and not there" for path in missing]
    if listed or list(ADDED.glob(f"*/{code}*.py*")):
        return []
    return [f"{shown(ADDED / row.group)}: ruff has no fixture for {code}: add {code}.py"]


def check_fixtures(row: Row) -> list[str]:
    if row.origin.startswith("ruff "):
        return check_vendored(row)
    folder = RULES / "resources" / row.group / row.name
    return [
        f"{shown(folder)}: `{row.name}` is registered and has no {kind}__<n> fixture, file or folder"
        for kind in ("bad", "ok")
        if not any(path.suffix == ".py" or path.is_dir() for path in folder.glob(f"{kind}__*"))
    ]


def main() -> int:
    rows, faults = inventory()
    waiting = lines_of(PENDING)
    rules = registered()
    names = [row.name for row in rows]
    faults += check_repeated(names, INVENTORY) + check_repeated(waiting, PENDING)
    faults += check_history(names, waiting)
    left = dropped()
    faults += [f"{shown(INVENTORY)}: `{row.name}` is {row.origin}, which {shown(DROPPED)} drops" for row in rows if row.origin in left]
    for row in rows:
        faults += check_written(row, rules, set(waiting))
    faults += [f"{shown(PENDING)}: `{name}` is not in the inventory" for name in waiting if name not in names]
    faults += [f"{shown(INVENTORY)}: `{name}` is registered and has no row" for name in rules if name not in names]
    for fault in faults:
        print(fault)
    if not faults:
        print(f"{len(names)} rules in the inventory, {len(rules)} registered, {len(waiting)} pending")
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main())
