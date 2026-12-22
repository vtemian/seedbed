from __future__ import annotations

import csv
import re
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if not __package__:
    sys.path.insert(0, str(ROOT))

from tools.check_core import drop_test_items, item_end, texts, tokenize

GRAMMAR = Path("crates/seedbed_typescript/grammar")
SRC = GRAMMAR.parent / "src"
STAGES = ("spec", "functions", "proofs")
FILES = (
    "manifest.tsv", "sources.tsv", "implementations.tsv", "theorems.txt",
    *(f"pending_{stage}.txt" for stage in STAGES),
)
PREFIXES = {"scanner": "scan_", "parser": "parse_", "check": "check_"}
PARSER_STAGES = {
    "initial": frozenset({"initial"}),
    "full": frozenset({"full"}),
    "shared": frozenset({"initial", "full"}),
}
MODULES = {"lexical": "scanner", "check": "check", "file": "parser", **dict.fromkeys(PARSER_STAGES, "parser")}


@dataclass
class Snapshot:
    modes: dict[str, set[str]]
    sources: dict[str, str]
    pending: dict[str, list[str]]
    theorems: frozenset[str] = frozenset()
    specified: dict[str, str] = field(default_factory=dict)
    parser_stages: dict[str, frozenset[str]] = field(default_factory=dict)

    def targets(self, stage: str, keys: set[str]) -> set[str]:
        if stage == "spec":
            return keys
        return keys | {f"full/{key}" for key in keys if self.parser_stages.get(key) == PARSER_STAGES["shared"]}

    def identity(self, stage: str, key: str) -> str:
        if stage != "spec" and self.parser_stages.get(key) == PARSER_STAGES["full"]:
            return f"full/{key}"
        return key


def snapshot(files: dict[str, str]) -> Snapshot:
    manifest = list(csv.DictReader(files["manifest.tsv"].splitlines(), delimiter="\t"))
    modes = {row["id"]: set(row["modes"].split(",")) for row in manifest}
    specified = {row["id"]: MODULES[row["body"]] for row in manifest if row.get("body") in MODULES}
    sources = csv.DictReader(files["sources.tsv"].splitlines(), delimiter="\t")
    return Snapshot(
        modes,
        {row["source"]: row["id"] for row in sources},
        {
            stage: files[f"pending_{stage}.txt"].splitlines()
            for stage in STAGES
            if f"pending_{stage}.txt" in files
        },
        theorem_rows(modes, files["theorems.txt"], specified) if "theorems.txt" in files else frozenset(),
        specified,
        {row["id"]: PARSER_STAGES[row["body"]] for row in manifest if row.get("body") in PARSER_STAGES},
    )


def require_phase(key: str, function: str, specified: dict[str, str] | None) -> None:
    if specified and (module := specified.get(key)):
        name = PREFIXES[module] + key.partition(".")[0]
        if not function.startswith(f"seedbed_typescript.{module}.") or function.rsplit(".", 1)[-1] != name:
            raise ValueError(f"Wrong phase for {key}: expected {module}.{name}, got {function}")


def theorem_rows(modes: dict[str, set[str]], ledger: str,
                 specified: dict[str, str] | None = None) -> frozenset[str]:
    header, *rows = ledger.splitlines()
    if header != "rule\tproof\tmodule\twitness" or not rows:
        raise ValueError("Invalid theorem ledger")
    proofs = set()
    witnesses = set()
    rules = set()
    required = set()
    choices: dict[str, set[str]] = {}
    for key in modes:
        choices.setdefault(key.partition(".")[0], set()).add(key)
    for row in rows:
        scope, proof, module, witness = row.split("\t")
        if proof in proofs or witness in witnesses:
            raise ValueError(f"Duplicate proof or witness {row}")
        proofs.add(proof)
        witnesses.add(witness)
        function = proof.rsplit(".", 1)[-1].removesuffix("_spec")
        if not proof.startswith("seedbed_typescript.") or not module.startswith("Proofs.TypeScript."):
            raise ValueError(f"Expected a TypeScript proof {row}")
        if witness != f"seedbed_typescript.coverage.{function}":
            raise ValueError(f"Unexpected witness for {proof}")
        if scope == "-":
            required.add(row)
            continue
        rule = scope.partition(".")[0]
        if rule not in choices or rule in rules:
            raise ValueError(f"Unknown or duplicate rule {rule}")
        if function not in {f"scan_{rule}", f"parse_{rule}", f"check_{rule}"} or not proof.endswith("_spec"):
            raise ValueError(f"Mismatched function for {rule}")
        ids = choices[rule]
        if scope != rule:
            listed = scope.split(",")
            ids = set(listed)
            if len(ids) != len(listed) or not ids <= choices[rule]:
                raise ValueError(f"Invalid or duplicate alternatives for {rule}: {scope}")
        for key in ids:
            require_phase(key, proof.removesuffix("_spec"), specified)
            required.add(f"{key}\t{proof}\t{module}\t{witness}")
        rules.add(rule)
    return frozenset(required)


def certified(modes: dict[str, set[str]], ledger: str, specified: dict[str, str] | None = None) -> set[str]:
    rows = theorem_rows(modes, ledger, specified)
    return {row.partition("\t")[0] for row in rows if not row.startswith("-\t")}


def rust_functions(files: dict[str, str]) -> set[str]:
    found = set()
    for path, source in files.items():
        if not path.endswith(".rs") or Path(path).name == "dispatch.rs":
            continue
        modules = Path(path).with_suffix("").parts
        if modules[0] not in PREFIXES:
            continue
        code = [token for token in tokenize(source) if token.kind != "comment"]
        tokens, _ = drop_test_items(code)
        depth = 0
        skip_until = 0
        for i, token in enumerate(tokens):
            if i < skip_until:
                continue
            if token.text == "#" and texts(tokens, i, 4) == ["#", "[", "test", "]"]:
                skip_until = item_end(tokens, i + 4)
                continue
            if token.text == "{":
                depth += 1
            elif token.text == "}":
                depth -= 1
            elif depth == 0 and token.text == "fn" and i + 1 < len(tokens):
                name = tokens[i + 1].text
                if name.startswith(PREFIXES[modules[0]]):
                    end = item_end(tokens, i)
                    if tokens[end - 1].text == "}" and tokens[end - 2].text != "{":
                        found.add(".".join(("seedbed_typescript", *modules, name)))
    return found


def implemented(ledger: str, functions: set[str], rules: set[str] | None = None,
                specified: dict[str, str] | None = None) -> set[str]:
    header, *rows = ledger.splitlines()
    if header != "id\tfunction" or not rows:
        raise ValueError("Invalid implementation ledger")
    alternatives = set()
    by_rule = {}
    for row in rows:
        key, function = row.split("\t")
        if not re.fullmatch(r"[a-z][a-z0-9_]*\.[a-z][a-z0-9_]*", key) or key in alternatives:
            raise ValueError(f"Invalid or duplicate implementation ID {key}")
        rule = key.split(".")[0]
        parts = function.split(".")
        if len(parts) < 3 or parts[0] != "seedbed_typescript" or parts[1] not in PREFIXES:
            raise ValueError(f"Invalid implementation path {function}")
        if parts[-1] != PREFIXES[parts[1]] + rule or by_rule.setdefault(rule, function) != function:
            raise ValueError(f"Mismatched function for {key}")
        require_phase(key, function, specified)
        if function not in functions:
            raise ValueError(f"Missing Rust function {function} for {key}")
        alternatives.add(key)
    if rules is not None:
        for function in sorted(functions):
            parts = function.split(".")
            rule = parts[-1].removeprefix(PREFIXES[parts[1]])
            if rule in rules and by_rule.get(rule) != function:
                raise ValueError(f"Unregistered Rust function {function}")
    return alternatives


def completed(current: Snapshot, ledger: str, functions: set[str]) -> dict[str, set[str]]:
    proofs = certified(current.modes, ledger, current.specified)
    return {"spec": set(current.specified), "functions": functions, "proofs": proofs}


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
        if stage == "functions":
            available = current.targets(stage, available)
        done = completed[stage]
        for key in sorted(done - available):
            errors.append(f"{stage} has no prerequisite for {key}")
        available = done
        if stage not in current.pending:
            errors.append(f"Missing pending_{stage}.txt")
            continue
        entries = current.pending[stage]
        expected = current.targets(stage, set(current.modes)) - done
        for key, count in Counter(entries).items():
            if count > 1:
                errors.append(f"Duplicate pending {stage} entry {key}")
            if key not in expected:
                errors.append(f"Unknown or completed {stage} entry {key}")
        for key in sorted(expected.difference(entries)):
            errors.append(f"Missing pending {stage} entry {key}")
        if prior and prior.pending:
            finished = prior.targets(stage, set(prior.modes)).difference(prior.pending[stage])
            previously_done = {prior.identity(stage, key) for key in finished}
            for key in sorted(set(entries)):
                if current.identity(stage, key) in previously_done:
                    errors.append(f"Reopened {stage} entry {key}")
    if prior:
        helpers = {"-\t" + row.partition("\t")[2] for row in current.theorems}
        for theorem in sorted(prior.theorems - current.theorems - helpers):
            errors.append(f"Lost required theorem {theorem}")
        for key, modes in prior.modes.items():
            if not modes <= current.modes.get(key, set()):
                errors.append(f"Lost alternative or mode for {key}")
        for key, stages in prior.parser_stages.items():
            for stage in sorted(stages - current.parser_stages.get(key, frozenset())):
                errors.append(f"Lost {stage} parser body for {key}")
        for source, key in prior.sources.items():
            if current.sources.get(source) != key:
                errors.append(f"Lost source mapping {source} to {key}")
    return errors


def main() -> int:
    folder = ROOT / GRAMMAR
    files = {name: (folder / name).read_text() for name in FILES}
    current = snapshot(files)
    tracked = subprocess.check_output(["git", "ls-files", "-z", "--", str(SRC)], cwd=ROOT, text=True)
    sources = {
        str(Path(path).relative_to(SRC)): (ROOT / path).read_text()
        for path in tracked.split("\0") if path.endswith(".rs")
    }
    rules = {key.split(".")[0] for key in current.modes}
    functions = implemented(files["implementations.tsv"], rust_functions(sources), rules, current.specified)
    errors = check(current, completed(current, files["theorems.txt"], functions), baseline(ROOT))
    for error in errors:
        print(error, file=sys.stderr)
    if not errors:
        counts = ", ".join(f"{len(current.pending[stage])} {stage}" for stage in STAGES)
        print(f"Pending TypeScript obligations — {counts}")
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
