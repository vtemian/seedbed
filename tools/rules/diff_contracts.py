from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

from corpus import ROOT, export, projects

ORACLE = ROOT / ".tools" / "rules-venv" / "bin" / "python"
SEEDBED = ROOT / "target" / "debug" / "seedbed"
FIXTURES = ROOT / "crates" / "seedbed_rules" / "resources" / "structure" / "import-contracts"
RULE = "import-contracts"
FAULTS = "pyproject.toml"


def output(command: list[str | Path], folder: Path, given: str = "") -> str:
    run = subprocess.run(command, cwd=folder, input=given, capture_output=True, text=True)
    if run.returncode not in (0, 1):
        raise SystemExit(f"{command[0]} failed in {folder}:\n{run.stderr}")
    return run.stdout


def chain_edges(chain: str) -> set[tuple[str, str]]:
    steps = [step.split(" & ") for step in chain.split(" -> ")]
    pairs = zip(steps, steps[1:])
    return {(importer, imported) for before, after in pairs for importer in before for imported in after}


def ours(folder: Path, names: list[str]) -> dict[str, tuple[str, set[tuple[str, str]]]]:
    rows = [json.loads(line) for line in output([SEEDBED, "survey", "--format", "json"], folder).splitlines()]
    found: dict[str, tuple[str, set[tuple[str, str]]]] = {name: ("kept", set()) for name in names}
    for row in rows:
        if row["rule"] != RULE:
            continue
        name = next(name for name in sorted(names, key=len, reverse=True) if row["message"].startswith(f"{name}: "))
        verdict, edges = found[name]
        if row["path"] == FAULTS:
            found[name] = ("error", edges)
            continue
        chain = row["message"].removeprefix(f"{name}: ").split(": ", 1)[1]
        found[name] = (verdict if verdict == "error" else "broken", edges | chain_edges(chain))
    return found


def named(contracts: list[dict]) -> list[str]:
    keys = ("layers", "containers", "modules", "source_modules", "forbidden_modules")
    listed = [
        text
        for contract in contracts
        for key in keys
        if key != "layers" or "containers" not in contract
        for text in contract.get(key, [])
    ]
    words = [word.strip(" ()") for text in listed for word in re.split(r"[|:]", text)]
    return sorted({word.split(".")[0] for word in words})


def theirs(folder: Path, contracts: list[dict]) -> list[dict]:
    seedbed = tomllib.loads((folder / "pyproject.toml").read_text())["tool"]["seedbed"]
    entries = [folder / entry for key in ("source", "scripts") for entry in seedbed.get(key, [])]
    bases = [folder, *entries, *(entry.parent for entry in entries)]
    found = {name: base for name in named(contracts) for base in reversed(bases) if (base / name / "__init__.py").is_file()}
    paths = sorted({str(base) for base in found.values()})
    asked = {"paths": paths, "roots": sorted(found), "contracts": contracts}
    script = ROOT / "tools" / "rules" / "contracts_oracle.py"
    return json.loads(output([ORACLE, "-I", "-B", script], folder, json.dumps(asked)))


def differs(label: str, folder: Path) -> bool:
    config = tomllib.loads((folder / "pyproject.toml").read_text())
    contracts = config["tool"]["seedbed"]["imports"]["contracts"]
    names = [contract["name"] for contract in contracts]
    seen = ours(folder, names)
    wrong = False
    counts = {"kept": 0, "broken": 0, "error": 0}
    for contract, answer in zip(contracts, theirs(folder, contracts), strict=True):
        name = contract["name"]
        verdict, edges = seen[name]
        counts[verdict] += 1
        oracle = {tuple(edge) for edge in answer["edges"]}
        extra = edges - oracle
        allowed = contract["type"] == "forbidden" and verdict == "broken" and oracle <= edges
        stricter = verdict == "error" and answer["verdict"] == "kept"
        if stricter:
            print(f"{label}: {name}: only seedbed refuses the contract, import-linter keeps it")
            continue
        if verdict != answer["verdict"] or (verdict == "broken" and edges != oracle and not allowed):
            wrong = True
            print(f"{label}: {name}: seedbed {verdict}, import-linter {answer['verdict']} {answer['detail']}")
            print(f"{label}: {name}: only seedbed: {sorted(extra)}, only import-linter: {sorted(oracle - edges)}")
        elif extra and verdict == "broken":
            print(f"{label}: {name}: seedbed also reports {sorted(extra)}")
    print(f"{label}: {len(contracts)} contracts, " + ", ".join(f"{count} {kind}" for kind, count in counts.items()))
    return wrong


def fixture(folder: Path) -> bool:
    with tempfile.TemporaryDirectory() as scratch:
        copy = Path(scratch) / folder.name
        shutil.copytree(folder, copy)
        return differs(folder.name, copy)


def main() -> int:
    if not ORACLE.is_file():
        raise SystemExit("no .tools/rules-venv: run `make rules-tools`")
    wrong = [fixture(folder) for folder in sorted(FIXTURES.iterdir()) if folder.is_dir()]
    wrong += [differs(row.name, export(row)) for row in projects()]
    return int(any(wrong))


if __name__ == "__main__":
    sys.exit(main())
