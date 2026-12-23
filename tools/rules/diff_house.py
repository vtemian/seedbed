from __future__ import annotations

import argparse
import ast
import csv
import json
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

from corpus import CORPUS, HERE, ROOT, STDLIB, export, pinned, projects, standard_library, tracked
from expected import EXPECTED, Difference

SEEDBED = ROOT / "target" / "debug" / "seedbed"
LISTING = ROOT / "target" / "debug" / "examples" / "corpus"
DIFFERENCES = ROOT / "crates" / "seedbed_rules" / "differences.md"
SYNTAX_ERROR = "syntax-error"
HEADING = re.compile(r"^(##|###) (\S+)$", re.MULTILINE)

Row = tuple[str, int, str]


@dataclass(frozen=True)
class Tree:
    name: str
    root: Path
    roles: dict[str, str]
    exempt: dict[str, frozenset[str]]
    found: dict[str, list[Row]]
    refused: list[Row]
    missed: list[str]


@dataclass(frozen=True)
class Reference:
    scripts: Path
    module: str


@dataclass(frozen=True)
class Result:
    lines: list[str]
    summary: str
    unexplained: int


def output(command: list[str], folder: Path) -> str:
    done = subprocess.run(command, cwd=folder, capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f"{' '.join(command)} in {folder}: exit {done.returncode}\n{done.stderr}")
    return done.stdout


def load(name: str, root: Path, wanted: list[str] | None) -> Tree:
    roles: dict[str, str] = {}
    exempt: dict[str, frozenset[str]] = {}
    for line in output([str(LISTING), str(root)], root).splitlines():
        kind, subject, detail = line.split("\t")
        if kind == "file":
            roles[subject] = detail
        else:
            exempt[subject] = frozenset(detail.split(",")) - {""}
    found: dict[str, list[Row]] = {rule: [] for rule in exempt}
    for line in output([str(SEEDBED), "survey", "--format", "json"], root).splitlines():
        row = json.loads(line)
        found[row["rule"]].append((row["path"], row["line"], row["message"]))
    missed = sorted(set(wanted or roles) - set(roles))
    return Tree(name, root, roles, exempt, found, found.pop(SYNTAX_ERROR), missed)


def trees() -> list[Tree]:
    loaded = [load(row.name, export(row), tracked(row)) for row in projects()]
    return [*loaded, load(STDLIB, standard_library(), None)]


def references() -> dict[str, Reference]:
    for row in pinned():
        export(row)
    with (HERE / "references.tsv").open(newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    return {row["rule"]: Reference(CORPUS / row["tree"] / row["folder"], row["module"]) for row in rows}


def python_reads(path: Path) -> bool:
    try:
        ast.parse(path.read_bytes())
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return False
    return True


def describe(tree: Tree) -> list[str]:
    lines = [f"{tree.name}: {len(tree.roles)} files read, {len(tree.missed)} left out, {len(tree.refused)} refused"]
    lines += [f"{tree.name}: left out: {path}" for path in tree.missed]
    for path, line, message in tree.refused:
        python = "accepts" if python_reads(tree.root / path) else "refuses"
        lines.append(f"{tree.name}: refused: {path}:{line}: {message} (python {python} it)")
    return lines


def ask(reference: Reference, tree: Tree, files: list[str]) -> tuple[list[Row], set[str]]:
    options = ["-B", "-X", "utf8", "-W", "ignore"]
    command = [sys.executable, *options, str(HERE / "reference.py"), str(reference.scripts), reference.module]
    done = subprocess.run(
        [*command, str(tree.root)],
        input="\n".join(files),
        cwd=tree.root,
        env={**os.environ, "SEEDBED_ROOT": str(tree.root)},
        capture_output=True,
        text=True,
    )
    if done.returncode:
        raise SystemExit(f"{reference.module} on {tree.name}: exit {done.returncode}\n{done.stderr}")
    answer = json.loads(done.stdout)
    return [(path, line, message) for path, line, message in answer["rows"]], set(answer["unread"])


def explanation(rule: str, difference: Difference) -> str | None:
    return next((name for name, holds in EXPECTED.get(rule, {}).items() if holds(difference)), None)


def compare(rule: str, reference: Reference, tree: Tree) -> Result:
    refused = {path for path, _, _ in tree.refused}
    skipped = tree.exempt[rule]
    files = [path for path, role in tree.roles.items() if role not in skipped and path not in refused]
    theirs, unread = ask(reference, tree, files)
    ours = [row for row in tree.found[rule] if row[0] not in unread]
    sides = {"seedbed": Counter(ours) - Counter(theirs), "reference": Counter(theirs) - Counter(ours)}
    explained: Counter[str] = Counter()
    lines = [f"{rule}: {tree.name}: the reference cannot read {path}" for path in sorted(unread)]
    unexplained = 0
    for side, rows in sides.items():
        for path, line, message in sorted(rows.elements()):
            name = explanation(rule, Difference(side, tree.root / path, path, line, message))
            if name is not None:
                explained[name] += 1
                continue
            unexplained += 1
            lines.append(f"{rule}: {tree.name}: only {side}: {path}:{line}: {message}")
    classes = "".join(f", {count} {name}" for name, count in sorted(explained.items()))
    summary = (
        f"{rule}: {tree.name}: {len(files)} files, seedbed {len(ours)}, reference {len(theirs)}, "
        f"{unexplained} unexplained, {explained.total()} explained{classes}"
    )
    return Result(lines, summary, unexplained)


def undocumented() -> list[str]:
    documented: set[tuple[str, str]] = set()
    rule = ""
    for level, name in HEADING.findall(DIFFERENCES.read_text()):
        if level == "##":
            rule = name
        else:
            documented.add((rule, name))
    coded = {(rule, name) for rule, classes in EXPECTED.items() for name in classes}
    shown = DIFFERENCES.relative_to(ROOT)
    lines = [f"{shown}: `{name}` of `{rule}` has a predicate and no entry" for rule, name in sorted(coded - documented)]
    lines += [f"{shown}: `{name}` of `{rule}` has no predicate" for rule, name in sorted(documented - coded)]
    return lines


def chosen(only: str | None, tree: Tree, known: dict[str, Reference]) -> list[str]:
    registered = sorted(tree.found)
    if only is not None and only not in registered:
        raise SystemExit(f"no registered rule with a reference is named `{only}`: {', '.join(registered)}")
    rules = registered if only is None else [only]
    for rule in rules:
        if rule not in known:
            raise SystemExit(f"tools/rules/references.tsv: `{rule}` has no reference")
    return rules


def main() -> int:
    parser = argparse.ArgumentParser(description="House rules against the scripts they replace.")
    parser.add_argument("--only")
    only = parser.parse_args().only
    faults = undocumented()
    known = references()
    loaded = trees()
    rules = chosen(only, loaded[0], known)
    pairs = [(rule, known[rule], tree) for rule in rules for tree in loaded]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(lambda pair: compare(*pair), pairs))
    for line in [*faults, *(line for tree in loaded for line in describe(tree))]:
        print(line)
    for line in [line for result in results for line in result.lines]:
        print(line)
    for result in results:
        print(result.summary)
    return 1 if faults or any(result.unexplained for result in results) else 0


if __name__ == "__main__":
    sys.exit(main())
