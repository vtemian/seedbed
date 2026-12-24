from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

from corpus import ROOT, export, projects

ORACLE = ROOT / ".tools" / "rules-venv" / "bin" / "python"
SEEDBED = ROOT / "target" / "debug" / "seedbed"
TRIALS = ROOT / "tools" / "rules" / "trials"
FIXTURES = ROOT / "crates" / "seedbed_rules" / "resources" / "structure" / "import-contracts"
RULE = "import-contracts"
FAULTS = "pyproject.toml"
CONTRACTS = "[[tool.seedbed.imports.contracts]]"
KEYS = "layers|modules|source_modules|forbidden_modules"
NOTHING = re.compile(rf"`(?:{KEYS}|[^`]*\*[^`]*)` matches no module")
SUBMODULE = "subpackages of external packages are not valid"
Edge = tuple[str, str]


@dataclass(frozen=True)
class Chain:
    pair: Edge
    steps: list[set[Edge]]

    @property
    def edges(self) -> set[Edge]:
        return set().union(*self.steps)

    @property
    def is_direct(self) -> bool:
        return len(self.steps) == 1


@dataclass
class Seen:
    faults: list[str] = field(default_factory=list)
    chains: list[Chain] = field(default_factory=list)

    @property
    def edges(self) -> set[Edge]:
        return set().union(*(chain.edges for chain in self.chains))

    @property
    def verdict(self) -> str:
        if any(not NOTHING.fullmatch(fault) for fault in self.faults):
            return "error"
        return "broken" if self.chains else "kept"


def output(command: list[str | Path], folder: Path, given: str = "") -> str:
    run = subprocess.run(command, cwd=folder, input=given, capture_output=True, text=True)
    if run.returncode not in (0, 1):
        raise SystemExit(f"{command[0]} failed in {folder}:\n{run.stderr}")
    return run.stdout


def steps(chain: str) -> list[set[Edge]]:
    places = [step.split(" & ") for step in chain.split(" -> ")]
    pairs = zip(places, places[1:])
    return [{(importer, imported) for importer in before for imported in after} for before, after in pairs]


def ours(folder: Path, names: list[str]) -> dict[str, Seen]:
    rows = [json.loads(line) for line in output([SEEDBED, "survey", "--format", "json"], folder).splitlines()]
    found = {name: Seen() for name in names}
    for row in rows:
        if row["rule"] != RULE:
            continue
        name = next(name for name in sorted(names, key=len, reverse=True) if row["message"].startswith(f"{name}: "))
        text = row["message"].removeprefix(f"{name}: ")
        if row["path"] == FAULTS:
            found[name].faults.append(text)
        else:
            pair, path = text.split(": ", 1)
            importer, imported = pair.split(" must not import ")
            found[name].chains.append(Chain((importer, imported), steps(path)))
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


def theirs(folder: Path, contracts: list[dict]) -> dict:
    seedbed = tomllib.loads((folder / "pyproject.toml").read_text())["tool"]["seedbed"]
    entries = [folder / entry for key in ("source", "scripts") for entry in seedbed.get(key, [])]
    bases = [folder, *entries, *(entry.parent for entry in entries)]
    found = {name: base for name in named(contracts) for base in reversed(bases) if (base / name / "__init__.py").is_file()}
    paths = sorted({str(base) for base in found.values()})
    asked = {"paths": paths, "roots": sorted(found), "contracts": contracts}
    script = ROOT / "tools" / "rules" / "contracts_oracle.py"
    return json.loads(output([ORACLE, "-I", "-B", script], folder, json.dumps(asked)))


def ends(chains: list[Chain], at: int) -> set[tuple[Edge, Edge]]:
    return {(chain.pair, edge) for chain in chains if not chain.is_direct for edge in chain.steps[at]}


def directs(chains: list[Chain]) -> set[tuple[Edge, Edge]]:
    return {(chain.pair, edge) for chain in chains if chain.is_direct for edge in chain.edges}


def shares(chain: Chain, at: int, known: set[tuple[Edge, Edge]]) -> bool:
    return any((chain.pair, edge) in known for edge in chain.steps[at])


def chain_faults(seen: list[Chain], oracle: list[Chain]) -> list[str]:
    faults = [f"only one tool reports the direct import {found}" for found in sorted(directs(seen) ^ directs(oracle))]
    last = ends(oracle, -1)
    unknown = [chain for chain in seen if not chain.is_direct and not shares(chain, -1, last)]
    heads, tails = ends(seen, 0), ends(seen, -1)
    missed = [chain for chain in oracle if not chain.is_direct and not shares(chain, 0, heads) and not shares(chain, -1, tails)]
    faults += [f"only seedbed reports a chain that ends so: {chain.steps}" for chain in unknown]
    return faults + [f"seedbed misses the chain {chain.steps}" for chain in missed]


def edge_faults(seen: set[Edge], oracle: set[Edge]) -> list[str]:
    if seen == oracle:
        return []
    return [f"only seedbed: {sorted(seen - oracle)}, only import-linter: {sorted(oracle - seen)}"]


def compared(contract: dict, seen: Seen, answer: dict) -> tuple[list[str], list[str]]:
    if SUBMODULE in answer["detail"] and seen.verdict != "error":
        return [], ["only import-linter refuses the submodule of an external package"]
    if seen.verdict != answer["verdict"]:
        return [f"seedbed {seen.verdict} {seen.faults}, import-linter {answer['verdict']} {answer['detail']}"], []
    notes = [f"only seedbed reports: {fault}" for fault in seen.faults if seen.verdict != "error"]
    if seen.verdict != "broken":
        return [], notes
    oracle = {tuple(edge) for edge in answer["edges"]}
    if contract["type"] != "forbidden":
        return edge_faults(seen.edges, oracle), notes
    chains = [Chain(tuple(one["pair"]), [{tuple(edge)} for edge in one["edges"]]) for one in answer["chains"]]
    if seen.edges != oracle:
        notes.append(f"other chains to the same imports: {len(seen.edges - oracle)} edges more, {len(oracle - seen.edges)} fewer")
    return chain_faults(seen.chains, chains), notes


def counted(verdicts: list[str]) -> str:
    return ", ".join(f"{verdicts.count(verdict)} {verdict}" for verdict in ("kept", "broken", "error"))


def differs(label: str, folder: Path) -> bool:
    config = tomllib.loads((folder / "pyproject.toml").read_text())
    contracts = config["tool"]["seedbed"]["imports"]["contracts"]
    seen = ours(folder, [contract["name"] for contract in contracts])
    asked = theirs(folder, contracts)
    answers = asked["answers"]
    imports = {tuple(edge) for edge in asked["imports"]}
    wrong = False
    for contract, answer in zip(contracts, answers, strict=True):
        found = seen[contract["name"]]
        faults, notes = compared(contract, found, answer)
        if SUBMODULE not in answer["detail"] and not found.edges <= imports:
            faults.append(f"not an import: {sorted(found.edges - imports)}")
        wrong |= bool(faults)
        for line in [*(f"DIFFERS: {fault}" for fault in faults), *notes]:
            print(f"{label}: {contract['name']}: {line}")
    print(f"{label}: {len(contracts)} contracts")
    print(f"  seedbed: {counted([one.verdict for one in seen.values()])}, {sum(len(one.edges) for one in seen.values())} edges")
    print(f"  import-linter: {counted([one['verdict'] for one in answers])}, {sum(len(one['edges']) for one in answers)} edges")
    return wrong


def without_allow(text: str) -> str:
    return re.sub(r"(?ms)^\[tool\.seedbed\.allow\..*?(?=^\[|\Z)", "", text)


def on_copy(label: str, folder: Path, config: str) -> bool:
    with tempfile.TemporaryDirectory() as scratch:
        copy = Path(scratch) / folder.name
        for path in folder.rglob("*.py"):
            target = copy / path.relative_to(folder)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
        (copy / "pyproject.toml").write_text(config)
        return differs(label, copy)


def fixture(folder: Path) -> bool:
    return on_copy(folder.name, folder, without_allow((folder / "pyproject.toml").read_text()))


def trial(path: Path, folder: Path) -> bool:
    config = (folder / "pyproject.toml").read_text()
    return on_copy(f"{path.stem} trials", folder, config[: config.index(CONTRACTS)] + path.read_text())


def main() -> int:
    if not ORACLE.is_file():
        raise SystemExit("no .tools/rules-venv: run `make rules-tools`")
    wrong = [fixture(folder) for folder in sorted(FIXTURES.iterdir()) if folder.is_dir()]
    exported = {row.name: export(row) for row in projects()}
    wrong += [differs(name, folder) for name, folder in exported.items()]
    wrong += [trial(path, exported[path.stem]) for path in sorted(TRIALS.glob("*.toml"))]
    return int(any(wrong))


if __name__ == "__main__":
    sys.exit(main())
