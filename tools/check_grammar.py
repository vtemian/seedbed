from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

if __package__:
    from .python_peg import read_rules, required
else:
    from python_peg import read_rules, required

ROOT = Path(__file__).resolve().parent.parent
GRAMMAR = ROOT / "crates" / "seedbed_python" / "grammar"
PARSER = ROOT / "crates" / "seedbed_python" / "src"
PROOFS = ROOT / "lean" / "Proofs"


def python_module(path: Path) -> bool:
    return path.with_suffix("").parts[0] not in {"CSS", "PHP", "Rust", "TypeScript"}


def python_theorems(folder: Path) -> set[str]:
    names = set()
    for path in folder.rglob("*.lean"):
        if not python_module(path.relative_to(folder)):
            continue
        names.update(re.findall(r"\btheorem (\w+)", path.read_text()))
    return names


def listed(path: Path) -> list[str]:
    if not path.exists():
        return []
    return [line.strip() for line in path.read_text().splitlines() if line.strip()]


def check_functions(wanted: list[str], rust: str, waiting: set[str], shown: str) -> list[str]:
    rows = []
    for name in wanted:
        written = re.search(rf"\bfn parse_{name}\b", rust) is not None
        if not written and name not in waiting:
            rows.append(f"{shown}: grammar rule `{name}` has no function `parse_{name}` and is not listed as pending")
        elif written and name in waiting:
            rows.append(f"{shown}: `parse_{name}` is written: remove `{name}` from this file")
    return rows


def check_proofs(wanted: list[str], lean: set[str], waiting: set[str], shown: str) -> list[str]:
    rows = []
    for name in wanted:
        proved = f"parse_{name}_spec" in lean
        if not proved and name not in waiting:
            rows.append(f"{shown}: grammar rule `{name}` has no theorem `parse_{name}_spec` and is not listed as pending")
        elif proved and name in waiting:
            rows.append(f"{shown}: `parse_{name}_spec` is proved: remove `{name}` from this file")
    return rows


def check_listed(wanted: list[str], path: Path, shown: str) -> list[str]:
    return [f"{shown}: `{name}` is not a required grammar rule" for name in listed(path) if name not in wanted]


def check_theorems(lean: set[str], path: Path, shown: str) -> list[str]:
    return [
        f"{shown}: required theorem `{name}` is missing from lean/Proofs"
        for name in listed(path)
        if name not in lean
    ]


def expect_arguments(text: str, start: int) -> str:
    depth = 0
    kept = []
    index = start
    while index < len(text):
        char = text[index]
        if char == '"':
            closing = re.compile(r'(\\.|[^"\\])*"', re.S).match(text, index + 1)
            index = closing.end() if closing else len(text)
            continue
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                return "".join(kept)
        kept.append(char)
        index += 1
    return "".join(kept)


def check_dead_code(root: Path) -> list[str]:
    rows = []
    for path in sorted(root.rglob("*.rs")):
        text = path.read_text()
        for found in re.finditer(r"(?<![.\w])expect\s*\(", text):
            arguments = expect_arguments(text, found.end() - 1)
            if re.search(r"\b(dead_code|unused\w*)\b", arguments) is None:
                continue
            line = text.count("\n", 0, found.start()) + 1
            rows.append(f"{path.relative_to(ROOT)}:{line}: `expect(dead_code)` and `expect(unused...)` are not allowed: delete the code")
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description="Every grammar rule has a parse function and a proof.")
    parser.add_argument("--list", action="store_true")
    arguments = parser.parse_args()
    rules = required(read_rules(GRAMMAR / "python.gram"))
    if arguments.list:
        for rule in rules:
            print(f"{rule.section}\t{rule.name}\t{'memo' if rule.memo else ''}\t{rule.line}")
        return 0
    wanted = [rule.name for rule in rules]
    rust = "\n".join(path.read_text() for path in sorted(PARSER.rglob("*.rs")))
    lean = python_theorems(PROOFS)
    functions = GRAMMAR / "pending_functions.txt"
    proofs = GRAMMAR / "pending_proofs.txt"
    theorems = GRAMMAR / "theorems.txt"
    rows = check_functions(wanted, rust, set(listed(functions)), str(functions.relative_to(ROOT)))
    rows += check_proofs(wanted, lean, set(listed(proofs)), str(proofs.relative_to(ROOT)))
    rows += check_listed(wanted, functions, str(functions.relative_to(ROOT)))
    rows += check_listed(wanted, proofs, str(proofs.relative_to(ROOT)))
    rows += check_theorems(lean, theorems, str(theorems.relative_to(ROOT)))
    rows += check_dead_code(ROOT / "crates")
    for row in rows:
        print(row)
    return 1 if rows else 0


if __name__ == "__main__":
    sys.exit(main())
