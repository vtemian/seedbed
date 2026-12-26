from __future__ import annotations

import argparse
import atexit
import csv
import importlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from collections import Counter
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from corpus import CORPUS, HERE, ROOT, STDLIB, export, projects, standard_library
from ruff_difference import Difference, Predicate
from ruff_groups import GROUPS

RUFF = ROOT / ".tools" / "rules-venv" / "bin" / "ruff"
SEEDBED = ROOT / "target" / "debug" / "seedbed"
LISTING = ROOT / "target" / "debug" / "examples" / "corpus"
RULES = ROOT / "crates" / "seedbed_rules"
RESOURCES = RULES / "resources"
CONFIG = HERE / "ruff.toml"
REFUSED = HERE / "ruff_refused.tsv"
SKIPS = HERE / "expected_files.tsv"
EXEMPT = HERE / "ruff_exempt.tsv"
INVENTORY = RULES / "inventory.tsv"
PINNED = re.compile(r"^ruff==(\S+)$", re.MULTILINE)
LOWEST = re.compile(r">=\s*3\.(\d+)")
HEADING = re.compile(r"^(##|###) (\S+)$", re.MULTILINE)
SYNTAX_ERROR = "syntax-error"
RUFF_SYNTAX_ERROR = "invalid-syntax"
FIXTURES = "fixtures"
PYTHON = (".py", ".pyi")
STUB = ".pyi"
BESIDE_A_STUB = "_beside_a_stub"
STAGE_CONFIG = '[tool.seedbed]\nsource = ["."]\n\n[project]\nrequires-python = ">={lowest}"\n'
CHUNK = 1000
ROLES = frozenset({"production", "test", "script", "migration"})

Place = tuple[str, int, int]


@dataclass(frozen=True)
class Run:
    lowest: str
    as_stubs: bool = False


RUNS = {
    FIXTURES: Run("3.14"),
    "fixtures-py313": Run("3.13"),
    "fixtures-py312": Run("3.12"),
    "fixtures-py310": Run("3.10"),
    "fixtures-stubs": Run("3.14", as_stubs=True),
}


@dataclass(frozen=True)
class Rule:
    name: str
    code: str
    group: str


@dataclass(frozen=True)
class Tree:
    name: str
    root: Path
    version: str
    files: list[str]
    wanted: dict[str, frozenset[str]]
    own: dict[str, frozenset[str]]
    roles: dict[str, str]
    exempt: dict[str, frozenset[str]]


@dataclass(frozen=True)
class Answers:
    ours: dict[str, Counter[Place]]
    theirs: dict[str, Counter[Place]]
    seedbed_refused: dict[str, str]
    ruff_refused: dict[str, str]


@dataclass(frozen=True)
class Result:
    rule: str
    lines: list[str]
    summary: str
    unexplained: int
    explained: frozenset[str]
    tree: str
    theirs: int


def output(command: list[str], folder: Path) -> str:
    done = subprocess.run(command, cwd=folder, capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f"{command[0]} in {folder}: exit {done.returncode}\n{done.stderr}")
    return done.stdout


def check_ruff() -> None:
    pinned = PINNED.search((HERE / "requirements.in").read_text())
    found = output([str(RUFF), "--version"], ROOT).split()[-1] if RUFF.is_file() else None
    if pinned is None or found != pinned[1]:
        raise SystemExit(f"ruff is {found or 'not installed'}, not {pinned and pinned[1]}: run `make rules-tools`")


def inventory_rows() -> list[list[str]]:
    return [line.split("\t") for line in INVENTORY.read_text().splitlines()[1:]]


def inventory_codes() -> frozenset[str]:
    return frozenset(origin.removeprefix("ruff ") for _, origin, _, _ in inventory_rows() if origin.startswith("ruff "))


def ruff_rules() -> dict[str, Rule]:
    rows = inventory_rows()
    groups = {name: group for name, origin, group, _ in rows if origin.startswith("ruff ")}
    listed = [line.split() for line in output([str(SEEDBED), "list"], ROOT).splitlines()]
    return {
        name: Rule(name, code, groups[name])
        for name, origin, code, *_ in listed
        if origin == "ruff" and name in groups
    }


def chosen(only: str | None, registered: dict[str, Rule]) -> list[Rule]:
    if only is None:
        return sorted(registered.values(), key=lambda rule: rule.code)
    found = [rule for rule in registered.values() if only in (rule.name, rule.code)]
    if not found:
        raise SystemExit(f"no registered ruff rule is named `{only}`")
    return found


def fixture_paths(rules: list[Rule]) -> dict[str, frozenset[str]]:
    listed: dict[str, set[str]] = {}
    for line in (RESOURCES / "ruff" / "fixtures.tsv").read_text().splitlines()[1:]:
        code, path = line.split("\t")
        listed.setdefault(code, set()).add(path)
    for code, path, _ in added_fixtures():
        listed.setdefault(code, set()).add(path)
    return {
        rule.name: frozenset(path for path in listed.get(rule.code, set()) if path.endswith(PYTHON)) for rule in rules
    }


def added_fixtures() -> list[tuple[str, str, Path]]:
    added = RESOURCES / "ruff_added"
    codes = inventory_codes()
    found = []
    strays = [path for path in added.glob("*") if path.is_file()]
    for entry in sorted([*strays, *added.glob("*/*")]):
        if entry.name.startswith("."):
            continue
        code = re.split(r"[._]", entry.name)[0]
        if code not in codes or entry.parent == added:
            raise SystemExit(f"{entry.relative_to(ROOT)}: not under a group folder and named after a code of the inventory")
        if entry.is_file():
            found.append((code, f"_added/{entry.relative_to(added).as_posix()}", entry))
            continue
        at_root = [path for path in sorted(entry.rglob("*")) if path.is_file()]
        found += [(code, path.relative_to(entry).as_posix(), path) for path in at_root]
    return found


def not_compared(rules: list[Rule]) -> list[str]:
    rows = [line.split("\t") for line in (RESOURCES / "ruff" / "fixtures.tsv").read_text().splitlines()[1:]]
    codes = {rule.code for rule in rules}
    return [f"{code}: not compared, not a Python file: {path}" for code, path in rows if code in codes and not path.endswith(PYTHON)]


def staged_as(path: str, run: Run) -> str:
    if not run.as_stubs or not path.endswith(".py"):
        return path
    stub = f"{path}i"
    return f"{BESIDE_A_STUB}/{stub}" if stub in stub_fixtures() else stub


@cache
def stub_fixtures() -> frozenset[str]:
    copied = RESOURCES / "ruff"
    found = [path.relative_to(copied).as_posix() for path in copied.rglob(f"*{STUB}")]
    return frozenset([*found, *(path for _, path, _ in added_fixtures() if path.endswith(STUB))])


def rename_modules(folder: Path, run: Run) -> None:
    for path in sorted(folder.rglob("*.py")):
        staged = folder / staged_as(path.relative_to(folder).as_posix(), run)
        staged.parent.mkdir(parents=True, exist_ok=True)
        path.rename(staged)


def stage(name: str, run: Run) -> Path:
    CORPUS.mkdir(parents=True, exist_ok=True)
    folder = Path(tempfile.mkdtemp(prefix=f"ruff-{name}-", dir=CORPUS))
    atexit.register(shutil.rmtree, folder, ignore_errors=True)
    skipped = shutil.ignore_patterns("LICENSE", "fixtures.tsv")
    shutil.copytree(RESOURCES / "ruff", folder, ignore=skipped, dirs_exist_ok=True)
    for _, path, source in added_fixtures():
        if (folder / path).exists():
            raise SystemExit(f"{source.relative_to(ROOT)}: a fixture is already staged as {path}")
        (folder / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, folder / path)
    if run.as_stubs:
        rename_modules(folder, run)
    (folder / "pyproject.toml").write_text(STAGE_CONFIG.format(lowest=run.lowest))
    return folder


def listing(root: Path) -> tuple[dict[str, str], dict[str, frozenset[str]]]:
    roles: dict[str, str] = {}
    exempt: dict[str, frozenset[str]] = {}
    for line in output([str(LISTING), str(root)], root).splitlines():
        kind, subject, detail = line.split("\t")
        if kind == "file":
            roles[subject] = detail
        elif kind == "rule":
            exempt[subject] = frozenset(detail.split(",")) - {""}
    return roles, exempt


def version_of(root: Path) -> str:
    config = tomllib.loads((root / "pyproject.toml").read_text())
    found = LOWEST.search(config.get("project", {}).get("requires-python", ""))
    if found is None:
        raise SystemExit(f"{root}: no lowest version in requires-python")
    return f"py3{found[1]}"


def fixtures_tree(name: str, run: Run, rules: list[Rule]) -> Tree:
    root = stage(name, run)
    roles, exempt = listing(root)
    everything = sorted(path.relative_to(root).as_posix() for path in root.rglob("*") if path.suffix in PYTHON)
    wrong = [path for path in everything if roles.get(path) != "production"]
    if wrong:
        raise SystemExit(f"fixtures that seedbed does not read as production code: {', '.join(wrong)}")
    own = fixture_paths(rules)
    missing = [rule.code for rule in rules if not own[rule.name]]
    if missing:
        raise SystemExit(f"no Python fixture for {', '.join(missing)}: add resources/ruff_added/<group>/<CODE>.py")
    own = {rule: frozenset(staged_as(path, run) for path in paths) for rule, paths in own.items()}
    wanted = {rule.name: frozenset(everything) for rule in rules}
    return Tree(name, root, version_of(root), everything, wanted, own, roles, exempt)


def project_tree(name: str, root: Path, rules: list[Rule]) -> Tree:
    roles, exempt = listing(root)
    files = sorted(roles)
    wanted = {rule.name: frozenset(files) for rule in rules}
    return Tree(name, root, version_of(root), files, wanted, wanted, roles, exempt)


def corpus_trees(rules: list[Rule]) -> list[Tree]:
    loaded = [project_tree(row.name, export(row), rules) for row in projects()]
    return [*loaded, project_tree(STDLIB, standard_library().root, rules)]


def seedbed_answers(tree: Tree, rules: list[Rule]) -> tuple[dict[str, Counter[Place]], dict[str, str]]:
    names = ",".join(rule.name for rule in rules)
    found: dict[str, Counter[Place]] = {rule.name: Counter() for rule in rules}
    refused: dict[str, str] = {}
    for row in output([str(LISTING), str(tree.root), "--only", names], tree.root).splitlines():
        rule, path, line, column, message = row.split("\t", 4)
        if rule == SYNTAX_ERROR:
            refused[path] = message
        else:
            found[rule][path, int(line), int(column)] += 1
    return found, refused


def ruff_answers(tree: Tree, rules: list[Rule]) -> tuple[dict[str, Counter[Place]], dict[str, str]]:
    names = {rule.code: rule.name for rule in rules}
    found: dict[str, Counter[Place]] = {rule.name: Counter() for rule in rules}
    refused: dict[str, str] = {}
    command = [
        str(RUFF), "check", "--config", str(CONFIG), "--select", ",".join(names), "--target-version", tree.version,
        "--ignore-noqa", "--no-cache", "--exit-zero", "--output-format", "json",
    ]
    for start in range(0, len(tree.files), CHUNK):
        for row in json.loads(output([*command, *tree.files[start : start + CHUNK]], tree.root)):
            path = Path(row["filename"]).relative_to(tree.root.resolve()).as_posix()
            if row["code"] == RUFF_SYNTAX_ERROR:
                refused.setdefault(path, row["message"].replace("\t", " ").replace("\n", " "))
            else:
                found[names[row["code"]]][path, row["location"]["row"], row["location"]["column"]] += 1
    return found, refused


def answers(tree: Tree, rules: list[Rule]) -> Answers:
    ours, seedbed_refused = seedbed_answers(tree, rules)
    theirs, ruff_refused = ruff_answers(tree, rules)
    return Answers(ours, theirs, seedbed_refused, ruff_refused)


def rows_of(path: Path) -> list[dict[str, str]]:
    with path.open(newline="") as file:
        return list(csv.DictReader(file, delimiter="\t", quoting=csv.QUOTE_NONE))


def refusals(found: Answers) -> dict[str, str]:
    by_ruff = {path: f"ruff: {message}" for path, message in found.ruff_refused.items()}
    return {**by_ruff, **found.seedbed_refused}


def refused_here(tree: Tree, found: dict[str, Answers]) -> dict[str, str]:
    here = refusals(found[tree.name])
    if tree.name == FIXTURES:
        return here
    if run := RUNS.get(tree.name):
        newest = {staged_as(path, run): reason for path, reason in refusals(found[FIXTURES]).items()}
        paths = here.keys() | newest.keys()
        return {
            f"{tree.name}:{path}": here.get(path, "accepted") for path in paths if here.get(path) != newest.get(path)
        }
    return {
        f"{tree.name}:{path}": f"ruff: {message}"
        for path, message in found[tree.name].ruff_refused.items()
        if path not in found[tree.name].seedbed_refused
    }


def unaccounted(loaded: list[Tree], found: dict[str, Answers]) -> list[str]:
    shown = REFUSED.relative_to(ROOT)
    names = {tree.name for tree in loaded}
    listed = {row["path"]: row["reason"] for row in rows_of(REFUSED)}
    listed = {path: reason for path, reason in listed.items() if (path.split(":")[0] if ":" in path else FIXTURES) in names}
    actual = {path: reason for tree in loaded for path, reason in refused_here(tree, found).items()}
    faults = [f"{path}: {reason}: not listed in {shown}" for path, reason in sorted(actual.items()) if listed.get(path) != reason]
    faults += [f"{path}: listed in {shown} and no longer refused that way" for path, reason in sorted(listed.items()) if actual.get(path) != reason]
    known = {(row["tree"], row["path"]) for row in rows_of(SKIPS) if row["kind"] == "refused"}
    return faults + [
        f"{tree.name}: {path}: refused by seedbed: {message}: not listed in {SKIPS.relative_to(ROOT)}"
        for tree in loaded
        if tree.name not in RUNS
        for path, message in sorted(found[tree.name].seedbed_refused.items())
        if (tree.name, path) not in known
    ]


def predicates() -> dict[str, dict[str, Predicate]]:
    sys.path.insert(0, str(HERE / "ruff_expected"))
    found: dict[str, dict[str, Predicate]] = {}
    for _, group, _ in GROUPS:
        for rule, classes in importlib.import_module(group).EXPECTED.items():
            found[rule] = classes
    return found


def misplaced(registered: dict[str, Rule]) -> list[str]:
    faults = []
    for _, group, _ in GROUPS:
        coded = {(rule, name) for rule, classes in importlib.import_module(group).EXPECTED.items() for name in classes}
        document = RULES / "differences" / f"{group}.md"
        documented: set[tuple[str, str]] = set()
        rule = ""
        for level, name in HEADING.findall(document.read_text()):
            if level == "##":
                rule = name
            else:
                documented.add((rule, name))
        module = f"tools/rules/ruff_expected/{group}.py"
        shown = document.relative_to(ROOT)
        faults += [f"{shown}: `{name}` of `{rule}` has a predicate and no entry" for rule, name in sorted(coded - documented)]
        faults += [f"{shown}: `{name}` of `{rule}` has no predicate" for rule, name in sorted(documented - coded)]
        faults += [
            f"{module}: `{rule}` is not a registered rule of {group}"
            for rule in sorted({rule for rule, _ in coded})
            if rule not in registered or registered[rule].group != group
        ]
    return faults


def places(rows: Counter[Place], path: str) -> frozenset[tuple[int, int]]:
    return frozenset((line, column) for found, line, column in rows if found == path)


def compare(rule: Rule, tree: Tree, found: Answers, expected: dict[str, Predicate]) -> Result:
    skipped = tree.exempt[rule.name]
    files = tree.wanted[rule.name] - set(found.seedbed_refused)
    counted = Counter(
        {place: count for place, count in found.theirs[rule.name].items() if tree.roles.get(place[0]) not in skipped}
    )
    ours = Counter({place: count for place, count in found.ours[rule.name].items() if place[0] in files})
    theirs = Counter({place: count for place, count in counted.items() if place[0] in files})
    sides = {"seedbed": ours - theirs, "ruff": theirs - ours}
    both = ours & theirs
    explained: Counter[str] = Counter()
    lines = []
    for side, rows in sides.items():
        for path, line, column in sorted(rows.elements()):
            difference = Difference(
                side, tree.root / path, path, line, column, places(sides["seedbed"], path), places(sides["ruff"], path), places(both, path)
            )
            name = next((name for name, holds in expected.items() if holds(difference)), None)
            if name is None:
                lines.append(f"{rule.code} {rule.name}: {tree.name}: only {side}: {path}:{line}:{column}")
            else:
                explained[name] += 1
    classes = "".join(f", {count} {name}" for name, count in sorted(explained.items()))
    summary = (
        f"{rule.code} {rule.name}: {tree.name}: {len(files)} files, seedbed {ours.total()}, ruff {theirs.total()}, "
        f"{len(lines)} unexplained, {explained.total()} explained{classes}"
    )
    on_own = sum(count for place, count in theirs.items() if place[0] in tree.own[rule.name])
    return Result(rule.name, lines, summary, len(lines), frozenset(explained), tree.name, on_own)


def idle(rules: list[Rule], expected: dict[str, dict[str, Predicate]], results: list[Result]) -> list[str]:
    used = {(result.rule, name) for result in results for name in result.explained}
    return [
        f"tools/rules/ruff_expected/{rule.group}.py: `{name}` of `{rule.name}` explains no difference in any tree"
        for rule in rules
        for name in expected.get(rule.name, {})
        if (rule.name, name) not in used
    ]


def nothing_to_compare(rules: list[Rule], results: list[Result]) -> list[str]:
    found: Counter[str] = Counter()
    for result in results:
        if result.tree in RUNS:
            found[result.rule] += result.theirs
    return [
        f"{rule.code} {rule.name}: nothing to compare: ruff reports nothing on its fixtures at any target"
        for rule in rules
        if not found[rule.name]
    ]


def wrong_exemptions(registered: dict[str, Rule], exempt: dict[str, frozenset[str]]) -> list[str]:
    decided: dict[str, set[str]] = {}
    for row in rows_of(EXEMPT):
        decided.setdefault(row["code"], set()).add(row["role"])
    shown = EXEMPT.relative_to(ROOT)
    faults = [f"{shown}: {code} is not a code of the inventory" for code in sorted(decided.keys() - inventory_codes())]
    faults += [
        f"{shown}: {code} has the unknown role `{role}`"
        for code, roles in sorted(decided.items())
        for role in sorted(roles - ROLES)
    ]
    for rule in sorted(registered.values(), key=lambda rule: rule.code):
        ours = sorted(exempt[rule.name])
        wanted = sorted(decided.get(rule.code, set()))
        if ours != wanted:
            faults.append(f"{rule.code} {rule.name}: exempt roles are {ours}, {shown} has {wanted}")
    return faults


def main() -> int:
    parser = argparse.ArgumentParser(description="Ruff rules against the pinned ruff.")
    parser.add_argument("--only", help="a code or a rule name")
    parser.add_argument("--corpus", action="store_true", help="also compare the pinned projects and the standard library")
    options = parser.parse_args()
    check_ruff()
    registered = ruff_rules()
    rules = chosen(options.only, registered)
    if not rules:
        print("no ruff rule is registered")
        return 0
    expected = predicates()
    loaded = [fixtures_tree(name, run, rules) for name, run in RUNS.items()]
    loaded += corpus_trees(rules) if options.corpus else []
    found = {tree.name: answers(tree, rules) for tree in loaded}
    results = [compare(rule, tree, found[tree.name], expected.get(rule.name, {})) for rule in rules for tree in loaded]
    faults = misplaced(registered) + unaccounted(loaded, found)
    faults += nothing_to_compare(rules, results) + wrong_exemptions(registered, loaded[0].exempt)
    faults += idle(rules, expected, results) if options.corpus else []
    for line in [line for result in results for line in result.lines]:
        print(line)
    for result in results:
        print(result.summary)
    for line in [*not_compared(rules), *faults]:
        print(line)
    return 1 if faults or any(result.unexplained for result in results) else 0


if __name__ == "__main__":
    sys.exit(main())
