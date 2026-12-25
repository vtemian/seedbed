from __future__ import annotations

import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

from corpus import ROOT, Pinned, git, projects
from ruff_groups import GROUPS, group_of

RUFF = ROOT / ".tools" / "rules-venv" / "bin" / "ruff"
RULES = ROOT / "crates" / "seedbed_rules"
INVENTORY = RULES / "inventory.tsv"
PENDING = RULES / "pending.txt"
DROPPED_TABLE = ROOT / "tools" / "rules" / "ruff_dropped.tsv"
DROPPED = frozenset(line.split("\t")[0] for line in DROPPED_TABLE.read_text().splitlines()[1:])
ENABLED = re.compile(r"linter\.rules\.enabled = \[(.*?)^\]", re.MULTILINE | re.DOTALL)


def run(*arguments: str) -> str:
    if not RUFF.is_file():
        raise SystemExit("ruff is not installed: run `make rules-tools`")
    done = subprocess.run([str(RUFF), *arguments], cwd=ROOT, capture_output=True, text=True)
    if done.returncode not in (0, 1):
        raise SystemExit(f"ruff {' '.join(arguments)}: exit {done.returncode}\n{done.stderr}")
    return done.stdout


def selected_by(row: Pinned) -> list[str]:
    show = git(row, "show", f"{row.commit}:pyproject.toml")
    text = subprocess.run(show, capture_output=True, text=True, check=True).stdout
    return tomllib.loads(text)["tool"]["ruff"]["lint"]["select"]


def enabled(selection: list[str]) -> list[str]:
    settings = run(
        "check", "--isolated", "--show-settings", "--target-version", "py314",
        "--select", ",".join(selection), str(Path(__file__)),
    )
    listed = ENABLED.search(settings)
    if listed is None:
        raise SystemExit("ruff printed no list of enabled rules")
    return re.findall(r"\(([A-Z]+[0-9]+)\)", listed[1])


def main() -> int:
    selection = sorted({code for row in projects() for code in selected_by(row)})
    codes = enabled(selection)
    names = {rule["code"]: rule["name"] for rule in json.loads(run("rule", "--all", "--output-format", "json"))}
    kept = sorted(set(codes) - DROPPED, key=lambda code: (group_of(code)[0], names[code]))
    header, *rows = INVENTORY.read_text().splitlines()
    known = {line.split("\t")[0]: line.split("\t")[1] for line in rows}
    clashes = [names[code] for code in kept if known.get(names[code], f"ruff {code}") != f"ruff {code}"]
    if clashes:
        raise SystemExit(f"a registered rule has the name of a ruff rule: {', '.join(clashes)}")
    added = [code for code in kept if names[code] not in known]
    rows += [f"{names[code]}\truff {code}\t{group_of(code)[1]}\t{group_of(code)[0]}" for code in added]
    INVENTORY.write_text("\n".join([header, *rows]) + "\n")
    waiting = PENDING.read_text().splitlines()
    for batch, _, _ in GROUPS:
        mine = sorted(names[code] for code in added if group_of(code)[0] == batch)
        if mine:
            waiting += [f"[{batch}]", *mine]
    if added:
        PENDING.write_text("\n".join(waiting) + "\n")
    print(f"{len(codes)} selected by {', '.join(selection)}, {len(set(codes) & DROPPED)} dropped, "
          f"{len(kept)} in the inventory, {len(added)} added")
    for batch, group, _ in GROUPS:
        mine = [code for code in kept if group_of(code)[0] == batch]
        print(f"{batch} {group} ({len(mine)}): {' '.join(sorted(mine))}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
