from __future__ import annotations

import argparse
import json
import re
import shutil
import sys
from collections import defaultdict
from pathlib import Path

from corpus import ROOT

RULES = ROOT / "crates" / "seedbed_rules"
VENDORED = RULES / "resources" / "ruff"
FIXTURES = VENDORED / "fixtures.tsv"
HEADER = "code\tpath"
VARIANT = re.compile(r'\((\w+), "([A-Z]*[0-9]+)"\)\s*=>\s*(?:\{\s*)?rules::[\w:]*::(\w+)')
BOUNDARY = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")
BLOCK = re.compile(r"^    \}\n", re.MULTILINE)
CASE = re.compile(r"#\[test_case\((.*?)\)\]\s*(?=#\[|fn |pub fn )", re.DOTALL)
RULE = re.compile(r"Rule::(\w+)")
PATH = re.compile(r'Path::new\("([^"]*)"\)(?:\.join\("([^"]*)"\))?')
FOUND = re.compile(r"^([A-Z]+[0-9]+) .*\n *--> (.+?):[0-9]+:[0-9]+", re.MULTILINE)


def inventory() -> dict[str, str]:
    rows = [line.split("\t") for line in (RULES / "inventory.tsv").read_text().splitlines()[1:]]
    return {name: origin.removeprefix("ruff ") for name, origin, _, _ in rows if origin.startswith("ruff ")}


def variants(source: Path, codes: dict[str, str]) -> dict[str, str]:
    text = (source / "src" / "codes.rs").read_text()
    named = {variant: BOUNDARY.sub("-", variant).lower() for _, _, variant in VARIANT.findall(text)}
    return {variant: codes[name] for variant, name in named.items() if name in codes}


def resolved(fixtures: Path, linter: str, written: str) -> Path | None:
    candidates = [fixtures / linter / written, fixtures / linter / "pyproject_toml" / written / "pyproject.toml"]
    if "/" in written:
        candidates.append(fixtures / written)
    for path in candidates:
        if path.is_file() and path.suffix in (".py", ".pyi", ".toml"):
            return path.relative_to(fixtures)
    return None


def tested(source: Path, fixtures: Path, codes: dict[str, str]) -> set[tuple[str, Path]]:
    found: set[tuple[str, Path]] = set()
    for module in sorted((source / "src" / "rules").glob("*/mod.rs")):
        linter = module.parent.name
        for block in BLOCK.split(module.read_text()):
            cases = CASE.findall(block)
            body = block[block.find("fn ") :]
            paired = [(RULE.findall(case), PATH.findall(case)) for case in cases]
            body_rules = RULE.findall(body)
            body_paths = PATH.findall(body)
            case_rules = [rule for rules, _ in paired for rule in rules]
            case_paths = [path for _, paths in paired for path in paths]
            pairs = [(rule, path) for rules, paths in paired for rule in rules for path in paths]
            pairs += [(rule, path) for rules, paths in paired if not paths for rule in rules for path in body_paths]
            pairs += [(rule, path) for rules, paths in paired if not rules for path in paths for rule in body_rules]
            if not case_rules and not case_paths:
                pairs += [(rule, path) for rule in body_rules for path in body_paths]
            for rule, (first, second) in pairs:
                path = resolved(fixtures, linter, f"{first}/{second}" if second else first)
                if path is not None and rule in codes:
                    found.add((codes[rule], path))
    return found


def snapshotted(source: Path, fixtures: Path, wanted: set[str]) -> set[tuple[str, Path]]:
    found: set[tuple[str, Path]] = set()
    for snapshot in sorted((source / "src" / "rules").glob("*/snapshots/*.snap")):
        linter = snapshot.parent.parent.name
        for code, written in FOUND.findall(snapshot.read_text()):
            path = resolved(fixtures, linter, written)
            if code in wanted and path is not None:
                found.add((code, path))
    return found


def packages(fixtures: Path, paths: set[Path]) -> set[Path]:
    folders = {folder for path in paths for folder in path.parents if folder != Path(".")}
    return {folder / "__init__.py" for folder in folders if (fixtures / folder / "__init__.py").is_file()}


def main() -> int:
    parser = argparse.ArgumentParser(description="Vendor ruff's fixtures from an unpacked source tree of its tag.")
    parser.add_argument("source", type=Path)
    top = parser.parse_args().source.resolve()
    source = top / "crates" / "ruff_linter"
    fixtures = source / "resources" / "test" / "fixtures"
    codes = inventory()
    wanted = set(codes.values())
    pairs = tested(source, fixtures, variants(source, codes)) | snapshotted(source, fixtures, wanted)
    copied = {path for _, path in pairs} | packages(fixtures, {path for _, path in pairs})
    shutil.rmtree(VENDORED, ignore_errors=True)
    for path in copied:
        (VENDORED / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(fixtures / path, VENDORED / path)
    shutil.copyfile(top / "LICENSE", VENDORED / "LICENSE")
    rows = sorted(f"{code}\t{path.as_posix()}" for code, path in pairs)
    FIXTURES.write_text("\n".join([HEADER, *rows]) + "\n")
    size = sum((VENDORED / path).stat().st_size for path in copied)
    print(json.dumps({"files": len(copied), "bytes": size, "pairs": len(rows)}))
    without = sorted(wanted - {code for code, _ in pairs})
    print(f"codes without a fixture: {' '.join(without) or 'none'}")
    return 1 if without else 0


if __name__ == "__main__":
    sys.exit(main())
