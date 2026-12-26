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

from corpus import CORPUS, HERE, ROOT, STDLIB, Library, export, pinned, projects, standard_library, tracked
from expected import EXPECTED, RENAMED, REWORDED, Difference

SEEDBED = ROOT / "target" / "debug" / "seedbed"
LISTING = ROOT / "target" / "debug" / "examples" / "corpus"
DIFFERENCES = ROOT / "crates" / "seedbed_rules" / "differences.md"
INVENTORY = ROOT / "crates" / "seedbed_rules" / "inventory.tsv"
SKIPS = HERE / "expected_files.tsv"
SYNTAX_ERROR = "syntax-error"
NO_REFERENCE = "none"
TEMPLATE_RULES = frozenset({"template-markup"})
TOOL = "venv"
VENV = ROOT / ".tools" / "rules-venv" / "bin" / "python"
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
    wanted: list[str]


@dataclass(frozen=True)
class Reference:
    scripts: Path
    module: str


@dataclass(frozen=True)
class Result:
    rule: str
    tree: str
    lines: list[str]
    summary: str
    unexplained: int
    explained: frozenset[str]
    unread: frozenset[str]


@dataclass(frozen=True, order=True)
class Skip:
    tree: str
    kind: str
    path: str
    detail: str


def output(command: list[str], folder: Path) -> str:
    done = subprocess.run(command, cwd=folder, capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f"{' '.join(command)} in {folder}: exit {done.returncode}\n{done.stderr}")
    return done.stdout


def survey(root: Path) -> list[dict]:
    return [json.loads(line) for line in output([str(SEEDBED), "survey", "--format", "json"], root).splitlines()]


def survey_without(root: Path, refused: set[str]) -> list[dict]:
    config = root / "pyproject.toml"
    written = config.read_text()
    excluded = json.dumps(sorted(f"/{path}" for path in refused))
    config.write_text(written.replace("[tool.seedbed]\n", f"[tool.seedbed]\nexclude = {excluded}\n", 1))
    try:
        return survey(root)
    finally:
        config.write_text(written)


def found_without_exemptions(root: Path) -> list[tuple[str, Row]]:
    lines = output([str(LISTING), str(root), "--unexempted"], root).splitlines()
    rows = [line.split("\t") for line in lines]
    return [(rule, (path, int(line), message)) for rule, path, line, message in rows]


def load(name: str, root: Path, wanted: list[str], only: str | None) -> Tree:
    roles: dict[str, str] = {}
    exempt: dict[str, frozenset[str]] = {}
    unexempted: set[str] = set()
    for line in output([str(LISTING), str(root)], root).splitlines():
        kind, subject, detail = line.split("\t")
        if kind == "file":
            roles[subject] = detail
        elif kind == "unexempted":
            unexempted.add(subject)
        else:
            exempt[subject] = frozenset(detail.split(",")) - {""}
    rows = survey(root)
    refused = [(row["path"], row["line"], row["message"]) for row in rows if row["rule"] == SYNTAX_ERROR]
    if refused:
        rows = survey_without(root, {path for path, _, _ in refused})
    found: dict[str, list[Row]] = {rule: [] for rule in exempt if rule != SYNTAX_ERROR}
    for row in rows:
        if row["rule"] not in unexempted:
            found[row["rule"]].append((row["path"], row["line"], row["message"]))
    if only is None or only in unexempted:
        for rule, finding in found_without_exemptions(root):
            found[rule].append(finding)
    return Tree(name, root, roles, exempt, found, refused, wanted)


def trees(library: Library, only: str | None) -> list[Tree]:
    loaded = [load(row.name, export(row), tracked(row), only) for row in projects()]
    return [*loaded, load(STDLIB, library.root, library.files, only)]


@dataclass(frozen=True)
class References:
    scripts: dict[str, Reference]
    absent: dict[str, str]


def references() -> References:
    for row in pinned():
        export(row)
    with (HERE / "references.tsv").open(newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    scripts = {
        row["rule"]: Reference(
            VENV if row["tree"] == TOOL else CORPUS / row["tree"] / row["folder"], row["module"]
        )
        for row in rows
        if row["tree"] != NO_REFERENCE
    }
    return References(scripts, {row["rule"]: row["module"] for row in rows if row["tree"] == NO_REFERENCE})


def python_reads(path: Path) -> bool:
    try:
        ast.parse(path.read_bytes())
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return False
    return True


def skips(tree: Tree, unread: frozenset[str]) -> set[Skip]:
    left = {Skip(tree.name, "left-out", path, "") for path in set(tree.wanted) - set(tree.roles)}
    refused = {Skip(tree.name, "refused", path, message) for path, _, message in tree.refused}
    return left | refused | {Skip(tree.name, "unreadable", path, "") for path in unread}


def compared(tree: Tree, unread: frozenset[str]) -> int:
    return len(set(tree.roles) - {path for path, _, _ in tree.refused} - unread)


def describe(tree: Tree, unread: frozenset[str]) -> list[str]:
    missed = sorted(set(tree.wanted) - set(tree.roles))
    lines = [
        f"{tree.name}: {compared(tree, unread)} files compared, {len(missed)} left out, "
        f"{len(tree.refused)} refused, {len(unread)} unreadable by the reference"
    ]
    lines += [f"{tree.name}: left out: {path}" for path in missed]
    for path, line, message in tree.refused:
        python = "accepts" if python_reads(tree.root / path) else "refuses"
        lines.append(f"{tree.name}: refused: {path}:{line}: {message} (python {python} it)")
    return lines


def listed() -> set[Skip]:
    with SKIPS.open(newline="") as file:
        rows = csv.DictReader(file, delimiter="\t", quoting=csv.QUOTE_NONE)
        return {Skip(row["tree"], row["kind"], row["path"], row["detail"]) for row in rows}


def told(skip: Skip) -> str:
    detail = f": {skip.detail}" if skip.detail else ""
    return f"{skip.tree}: {skip.kind}: {skip.path}{detail}"


def unaccounted(loaded: list[Tree], unread: dict[str, frozenset[str]]) -> list[str]:
    shown = SKIPS.relative_to(ROOT)
    wanted = {tree.name: set(tree.wanted) for tree in loaded}
    actual = {skip for tree in loaded for skip in skips(tree, unread[tree.name])}
    expected = listed()
    faults = [f"{tree.name}: no file was compared" for tree in loaded if not compared(tree, unread[tree.name])]
    faults += [f"{told(skip)}: not listed in {shown}" for skip in sorted(actual - expected)]
    for skip in sorted(expected - actual):
        if skip.tree not in wanted:
            faults.append(f"{told(skip)}: {shown} names a tree that does not exist")
        elif skip.path in wanted[skip.tree]:
            faults.append(f"{told(skip)}: listed in {shown} and no longer happens")
    return faults


def asking(reference: Reference) -> list[str]:
    options = ["-B", "-X", "utf8", "-W", "ignore"]
    if reference.scripts != VENV:
        return [sys.executable, *options, str(HERE / "reference.py"), str(reference.scripts), reference.module]
    if not VENV.is_file():
        raise SystemExit(f"{reference.module} is not installed: run `make rules-tools`")
    return [str(VENV), *options, str(HERE / f"reference_{reference.module}.py")]


def ask(reference: Reference, tree: Tree, files: list[str]) -> tuple[list[Row], set[str]]:
    command = asking(reference)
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


def templates(root: Path) -> list[str]:
    pages = (path.relative_to(root) for path in root.rglob("*.html"))
    return sorted(page.as_posix() for page in pages if "templates" in page.parts[:-1])


def explanation(rule: str, difference: Difference) -> str | None:
    return next((name for name, holds in EXPECTED.get(rule, {}).items() if holds(difference)), None)


def at(rows: Counter[Row], path: str) -> frozenset[tuple[int, str]]:
    return frozenset((line, message) for found, line, message in rows if found == path)


def compare(rule: str, reference: Reference, tree: Tree) -> Result:
    refused = {path for path, _, _ in tree.refused}
    sources = [path for path in tree.roles if path not in refused]
    files = templates(tree.root) if rule in TEMPLATE_RULES else sources
    answered, unread = ask(reference, tree, files)
    skipped = tree.exempt[rule]
    prefix = REWORDED.get(rule, "")
    old, new = RENAMED.get(rule, ("", ""))
    theirs = [
        (path, line, prefix + text.replace(old, new))
        for path, line, text in answered
        if tree.roles.get(path) not in skipped
    ]
    ours = [row for row in tree.found[rule] if row[0] not in unread and tree.roles.get(row[0]) not in skipped]
    sides = {"seedbed": Counter(ours) - Counter(theirs), "reference": Counter(theirs) - Counter(ours)}
    explained: Counter[str] = Counter()
    lines = [f"{rule}: {tree.name}: the reference cannot read {path}" for path in sorted(unread)]
    unexplained = 0
    for side, rows in sides.items():
        for path, line, message in sorted(rows.elements()):
            unmatched = [at(sides[other], path) for other in ("seedbed", "reference")]
            name = explanation(rule, Difference(side, tree.root / path, path, line, message, *unmatched))
            if name is not None:
                explained[name] += 1
                continue
            unexplained += 1
            lines.append(f"{rule}: {tree.name}: only {side}: {path}:{line}: {message}")
    classes = "".join(f", {count} {name}" for name, count in sorted(explained.items()))
    summary = (
        f"{rule}: {tree.name}: {len(files) - len(unread)} files, seedbed {len(ours)}, reference {len(theirs)}, "
        f"{unexplained} unexplained, {explained.total()} explained{classes}"
    )
    return Result(rule, tree.name, lines, summary, unexplained, frozenset(explained), frozenset(unread))


def idle(rules: list[str], registered: list[str], results: list[Result], library: Library) -> list[str]:
    shown = "tools/rules/expected.py"
    faults = [
        f"{shown}: `{rule}` has predicates and is not a registered rule"
        for rule in sorted(set(EXPECTED) - set(registered))
    ]
    used = {(result.rule, name) for result in results for name in result.explained}
    return faults + [
        f"{shown}: `{name}` of `{rule}` explains no difference in any tree. If it matches only in the full "
        f"standard library, set SEEDBED_STDLIB to one (this run read {library.source}); otherwise remove it"
        for rule in rules
        for name in EXPECTED.get(rule, {})
        if (rule, name) not in used
    ]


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


def from_ruff() -> frozenset[str]:
    rows = [line.split("\t") for line in INVENTORY.read_text().splitlines()[1:]]
    return frozenset(name for name, origin, _, _ in rows if origin.startswith("ruff "))


def chosen(only: str | None, registered: list[str]) -> list[str]:
    if only is not None and only not in registered:
        raise SystemExit(f"no registered rule is named `{only}`: {', '.join(registered)}")
    return registered if only is None else [only]


def unreferenced(rules: list[str], known: References) -> list[str]:
    return [
        f"tools/rules/references.tsv: `{rule}` has no row: name its script, or `{NO_REFERENCE}` and the reason"
        for rule in rules
        if rule not in known.scripts and rule not in known.absent
    ]


def main() -> int:
    parser = argparse.ArgumentParser(description="House rules against the scripts they replace.")
    parser.add_argument("--only")
    only = parser.parse_args().only
    faults = undocumented()
    known = references()
    library = standard_library()
    loaded = trees(library, only)
    registered = sorted(set(loaded[0].exempt) - from_ruff())
    rules = chosen(only, registered)
    faults += unreferenced(rules, known)
    pairs = [(rule, known.scripts[rule], tree) for rule in rules if rule in known.scripts for tree in loaded]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(lambda pair: compare(*pair), pairs))
    unread = {
        tree.name: frozenset().union(*(result.unread for result in results if result.tree == tree.name))
        for tree in loaded
    }
    faults += unaccounted(loaded, unread) + idle(rules, registered, results, library)
    print(f"{STDLIB}: Python {library.version} from {library.source}")
    for line in [line for tree in loaded for line in describe(tree, unread[tree.name])]:
        print(line)
    for line in [line for result in results for line in result.lines]:
        print(line)
    for result in results:
        print(result.summary)
    for rule in rules:
        if rule in known.absent:
            print(f"{rule}: not compared: {known.absent[rule]}")
    for fault in faults:
        print(fault)
    return 1 if faults or any(result.unexplained for result in results) else 0


if __name__ == "__main__":
    sys.exit(main())
