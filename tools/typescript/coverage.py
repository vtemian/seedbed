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
SHARED = "seedbed_typescript.check.regex.check_regex"
RECURSIVE = "seedbed_typescript.parser.recursive."
ENTRY_MODULE = "Proofs.TypeScript.Parser.DriverEntries"
JAVASCRIPT = "seedbed_typescript.parser.full.javascript."
JAVASCRIPT_ENTRIES = {
    JAVASCRIPT + "source.parse_source_file": "Proofs.TypeScript.JavaScript.File",
}
ParserStages = dict[str, frozenset[str]]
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
    stages = {row["id"]: PARSER_STAGES[row["body"]] for row in manifest if row.get("body") in PARSER_STAGES}
    modes = {row["id"]: set(row["modes"].split(",")) for row in manifest}
    specified = {row["id"]: MODULES[row["body"]] for row in manifest if row.get("body") in MODULES}
    sources = csv.DictReader(files["sources.tsv"].splitlines(), delimiter="\t")
    theorems = theorem_rows(modes, files["theorems.txt"], specified, stages) if "theorems.txt" in files else frozenset()
    if "implementations.tsv" in files:
        registry = dict(row.split("\t") for row in files["implementations.tsv"].splitlines()[1:])
        for row in sorted(theorems):
            key, proof, _, _ = row.split("\t")
            if key != "-" and registry.get(key) != proof.removesuffix("_spec"):
                raise ValueError(f"No matching implementation for {key} and {proof}")
    return Snapshot(
        modes,
        {row["source"]: row["id"] for row in sources},
        {
            stage: files[f"pending_{stage}.txt"].splitlines()
            for stage in STAGES
            if f"pending_{stage}.txt" in files
        },
        theorems,
        specified,
        stages,
    )


def combined(rule: str) -> str:
    return f"check_{rule.removesuffix('_check')}s"


def names(rule: str) -> set[str]:
    found = {f"check_{rule}", combined(rule)}
    return found | {SHARED.rsplit(".", 1)[-1]} if rule.startswith("regex_") else found


def named(function: str, module: str, rule: str) -> bool:
    name = function.rsplit(".", 1)[-1]
    return name == PREFIXES[module] + rule or (module == "check" and name in names(rule))


def require_phase(key: str, function: str, specified: dict[str, str] | None) -> None:
    if specified and (module := specified.get(key)):
        rule = key.partition(".")[0]
        name = PREFIXES[module] + rule
        if not function.startswith(f"seedbed_typescript.{module}.") or not named(function, module, rule):
            raise ValueError(f"Wrong phase for {key}: expected {module}.{name}, got {function}")


def registration(key: str, function: str, stages: ParserStages | None) -> tuple[str, bool]:
    plain = key.removeprefix("full/")
    rule = plain.partition(".")[0]
    bodies = (stages or {}).get(plain, frozenset())
    recursive = function.startswith(RECURSIVE)
    if key != plain and (bodies != PARSER_STAGES["shared"] or not recursive):
        raise ValueError(f"Invalid full qualification for {key}")
    full = key != plain or bodies == PARSER_STAGES["full"]
    if recursive and (not full or function != RECURSIVE + "parse_" + rule):
        raise ValueError(f"Invalid recursive entry for {key}")
    if full and not recursive and any(
        name.startswith(rule + ".") and "initial" in forms for name, forms in (stages or {}).items()
    ):
        raise ValueError(f"Missing recursive entry for {key}")
    return rule, full


def theorem_rows(modes: dict[str, set[str]], ledger: str, specified: dict[str, str] | None = None,
                 parser_stages: ParserStages | None = None) -> frozenset[str]:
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
        together = proof == SHARED + "_spec" and scope != "-"
        if not together and (proof in proofs or witness in witnesses):
            raise ValueError(f"Duplicate proof or witness {row}")
        proofs.add(proof)
        witnesses.add(witness)
        function = proof.rsplit(".", 1)[-1].removesuffix("_spec")
        if not proof.startswith("seedbed_typescript.") or not module.startswith("Proofs.TypeScript."):
            raise ValueError(f"Expected a TypeScript proof {row}")
        recursive = proof.startswith(RECURSIVE)
        namespace = "recursive." if recursive else ""
        if witness != f"seedbed_typescript.coverage.{namespace}{function}":
            raise ValueError(f"Unexpected witness for {proof}")
        if recursive != (module == ENTRY_MODULE) or (recursive and "." not in scope):
            raise ValueError(f"Expected explicit recursive alternatives and proof module for {proof}")
        if scope == "-":
            required.add(row)
            continue
        rule = scope.removeprefix("full/").partition(".")[0]
        if rule not in choices:
            raise ValueError(f"Unknown or duplicate rule {rule}")
        ids = choices[rule]
        if scope != rule:
            listed = scope.split(",")
            ids = set(listed)
            if len(ids) != len(listed) or any(key.removeprefix("full/") not in choices[rule] for key in ids):
                raise ValueError(f"Invalid or duplicate alternatives for {rule}: {scope}")
        target = proof.removesuffix("_spec")
        keys = {registration(key, target, parser_stages) for key in ids}
        if len(keys) != 1:
            raise ValueError(f"Mixed parser stages in {scope}")
        identity = keys.pop()
        if identity in rules:
            raise ValueError(f"Unknown or duplicate rule {rule}")
        if function not in {f"scan_{rule}", f"parse_{rule}"} | names(rule) or not proof.endswith("_spec"):
            raise ValueError(f"Mismatched function for {rule}")
        for key in ids:
            require_phase(key.removeprefix("full/"), target, specified)
            required.add(f"{key}\t{proof}\t{module}\t{witness}")
        rules.add(identity)
    return frozenset(required)


def certified(modes: dict[str, set[str]], ledger: str, specified: dict[str, str] | None = None,
              parser_stages: ParserStages | None = None) -> set[str]:
    rows = theorem_rows(modes, ledger, specified, parser_stages)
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


def javascript_entries(functions: set[str], theorems: frozenset[str]) -> set[str]:
    found = {name for name in functions if name.startswith(JAVASCRIPT)}
    if extra := found - JAVASCRIPT_ENTRIES.keys():
        raise ValueError(f"Unregistered JavaScript function {min(extra)}")
    for name, module in JAVASCRIPT_ENTRIES.items():
        if name not in found:
            raise ValueError(f"Missing JavaScript function {name}")
        owner, operation = name.rsplit(".", 1)
        proof = f"{owner}.javascript_{operation}_spec"
        witness = f"seedbed_typescript.coverage.javascript_{operation}"
        if f"-\t{proof}\t{module}\t{witness}" not in theorems:
            raise ValueError(f"Missing JavaScript proof for {name}")
    return found


def implemented(ledger: str, functions: set[str], rules: set[str] | None = None,
                specified: dict[str, str] | None = None,
                parser_stages: ParserStages | None = None) -> set[str]:
    header, *rows = ledger.splitlines()
    if header != "id\tfunction" or not rows:
        raise ValueError("Invalid implementation ledger")
    alternatives = set()
    by_rule = {}
    for row in rows:
        key, function = row.split("\t")
        if not re.fullmatch(r"(?:full/)?[a-z][a-z0-9_]*\.[a-z][a-z0-9_]*", key) or key in alternatives:
            raise ValueError(f"Invalid or duplicate implementation ID {key}")
        entry = registration(key, function, parser_stages)
        rule = entry[0]
        parts = function.split(".")
        if len(parts) < 3 or parts[0] != "seedbed_typescript" or parts[1] not in PREFIXES:
            raise ValueError(f"Invalid implementation path {function}")
        if not named(function, parts[1], rule) or by_rule.setdefault(entry, function) != function:
            raise ValueError(f"Mismatched function for {key}")
        require_phase(key.removeprefix("full/"), function, specified)
        if function not in functions:
            raise ValueError(f"Missing Rust function {function} for {key}")
        alternatives.add(key)
    if rules is not None:
        registered = set(by_rule.values())
        for function in sorted(functions):
            parts = function.split(".")
            rule = parts[-1].removeprefix(PREFIXES[parts[1]])
            if rule in rules and not {function, ".".join([*parts[:-1], combined(rule)])} & registered:
                raise ValueError(f"Unregistered Rust function {function}")
    return alternatives


def completed(current: Snapshot, ledger: str, functions: set[str]) -> dict[str, set[str]]:
    proofs = certified(current.modes, ledger, current.specified, current.parser_stages)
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
            key, _, evidence = theorem.partition("\t")
            if (prior.parser_stages.get(key) == PARSER_STAGES["full"]
                    and current.parser_stages.get(key) == PARSER_STAGES["shared"]
                    and f"full/{key}\t{evidence}" in current.theorems):
                continue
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
    entries = rust_functions(sources)
    javascript = javascript_entries(entries, current.theorems)
    functions = implemented(files["implementations.tsv"], entries - javascript, rules,
                            current.specified, current.parser_stages)
    errors = check(current, completed(current, files["theorems.txt"], functions), baseline(ROOT))
    for error in errors:
        print(error, file=sys.stderr)
    if not errors:
        counts = ", ".join(f"{len(current.pending[stage])} {stage}" for stage in STAGES)
        print(f"Pending TypeScript obligations — {counts}")
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
