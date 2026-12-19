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
FILES = ("manifest.tsv", "sources.tsv", "theorems.txt", *(f"pending_{stage}.txt" for stage in STAGES))


@dataclass
class Snapshot:
    modes: dict[str, set[str]]
    sources: dict[str, str]
    pending: dict[str, list[str]]
    theorems: frozenset[str] = frozenset()
    specified: frozenset[str] = frozenset()


def snapshot(files: dict[str, str]) -> Snapshot:
    manifest = list(csv.DictReader(files["manifest.tsv"].splitlines(), delimiter="\t"))
    sources = csv.DictReader(files["sources.tsv"].splitlines(), delimiter="\t")
    return Snapshot(
        {row["id"]: set(row["modes"].split(",")) for row in manifest},
        {row["source"]: row["id"] for row in sources},
        {
            stage: files[f"pending_{stage}.txt"].splitlines()
            for stage in STAGES
            if f"pending_{stage}.txt" in files
        },
        frozenset(files.get("theorems.txt", "").splitlines()[1:]),
        frozenset(row["id"] for row in manifest if row.get("body") in {"initial", "lexical"}),
    )


def certified(modes: dict[str, set[str]], ledger: str) -> set[str]:
    header, *rows = ledger.splitlines()
    if header != "rule\tproof\tmodule\twitness" or not rows:
        raise ValueError("Invalid theorem ledger")
    proofs = set()
    witnesses = set()
    rules = set()
    names = {key.split(".")[0] for key in modes}
    for row in rows:
        rule, proof, module, witness = row.split("\t")
        if proof in proofs or witness in witnesses:
            raise ValueError(f"Duplicate proof or witness {row}")
        proofs.add(proof)
        witnesses.add(witness)
        function = proof.rsplit(".", 1)[-1].removesuffix("_spec")
        if not proof.startswith("seedbed_typescript.") or not module.startswith("Proofs.TypeScript."):
            raise ValueError(f"Expected a TypeScript proof {row}")
        if witness != f"seedbed_typescript.coverage.{function}":
            raise ValueError(f"Unexpected witness for {proof}")
        if rule == "-":
            continue
        if rule not in names or rule in rules:
            raise ValueError(f"Unknown or duplicate rule {rule}")
        if function not in {f"scan_{rule}", f"parse_{rule}", f"check_{rule}"} or not proof.endswith("_spec"):
            raise ValueError(f"Mismatched function for {rule}")
        rules.add(rule)
    return {key for key in modes if key.split(".")[0] in rules}


def completed(current: Snapshot, ledger: str) -> dict[str, set[str]]:
    whole_rules = certified(current.modes, ledger)
    return {"spec": set(current.specified), "functions": whole_rules, "proofs": whole_rules}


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
        for theorem in sorted(prior.theorems - current.theorems):
            errors.append(f"Lost required theorem {theorem}")
        for key, modes in prior.modes.items():
            if not modes <= current.modes.get(key, set()):
                errors.append(f"Lost alternative or mode for {key}")
        for source, key in prior.sources.items():
            if current.sources.get(source) != key:
                errors.append(f"Lost source mapping {source} to {key}")
    return errors


def main() -> int:
    folder = ROOT / GRAMMAR
    files = {name: (folder / name).read_text() for name in FILES}
    current = snapshot(files)
    errors = check(current, completed(current, files["theorems.txt"]), baseline(ROOT))
    for error in errors:
        print(error, file=sys.stderr)
    if not errors:
        counts = ", ".join(f"{len(current.pending[stage])} {stage}" for stage in STAGES)
        print(f"Pending TypeScript alternatives — {counts}")
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
