from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GRAMMAR = ROOT / "crates" / "seedbed_python" / "grammar"
PARSER = ROOT / "crates" / "seedbed_python" / "src"
PROOFS = ROOT / "lean" / "Proofs"
START = "file"
HEADER = re.compile(r"^([a-z_][a-z0-9_]*)(\[[^\]]*\])?\s*(\(memo\))?\s*:(.*)$")
SECTION = re.compile(r"^# ([A-Z][A-Za-z &]+)$")
WORD = re.compile(r"[a-z_][a-z0-9_]*")


@dataclass(frozen=True)
class Rule:
    name: str
    section: str
    memo: bool
    line: int
    text: str


def strip_actions(text: str) -> str:
    out: list[str] = []
    depth = 0
    quote = ""
    for char in text:
        if quote:
            quote = "" if char == quote else quote
            continue
        if depth == 0 and char in "'\"":
            quote = char
        elif char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
        elif depth == 0:
            out.append(char)
    return "".join(out)


def strip_comment(line: str) -> str:
    quote = ""
    for index, char in enumerate(line):
        if quote:
            quote = "" if char == quote else quote
        elif char in "'\"":
            quote = char
        elif char == "#":
            return line[:index]
    return line


def read_rules(path: Path) -> list[Rule]:
    rules: list[Rule] = []
    section = "Start"
    name = ""
    memo = False
    start = 0
    body: list[str] = []
    for number, raw in enumerate(path.read_text().splitlines(), start=1):
        heading = SECTION.match(raw)
        header = HEADER.match(raw)
        if (heading or header) and name:
            rules.append(Rule(name, current, memo, start, "\n".join(body).rstrip()))
            name = ""
        if heading:
            section = heading.group(1).strip().title()
        elif header:
            name, memo, start, current = header.group(1), bool(header.group(3)), number, section
            body = [raw]
        elif name and not raw.startswith("#"):
            body.append(raw)
    if name:
        rules.append(Rule(name, current, memo, start, "\n".join(body).rstrip()))
    return rules


def references(rule: Rule, names: set[str]) -> set[str]:
    lines = [strip_comment(line) for line in rule.text.splitlines()]
    text = strip_actions("\n".join(lines).split(":", 1)[1])
    text = re.sub(r"[a-z_][a-z0-9_]*(\[[^\]]*\])?=", "", text)
    return {word for word in WORD.findall(text) if word in names}


def required(rules: list[Rule]) -> list[Rule]:
    kept = {rule.name: rule for rule in rules if not rule.name.startswith("invalid_")}
    names = set(kept)
    seen: set[str] = set()
    stack = [START]
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        seen.add(name)
        stack.extend(references(kept[name], names) - seen)
    return [rule for rule in rules if rule.name in seen]


def sources(folder: Path, suffix: str) -> str:
    if not folder.exists():
        return ""
    return "\n".join(path.read_text() for path in sorted(folder.rglob(f"*{suffix}")))


def listed(path: Path) -> list[str]:
    if not path.exists():
        return []
    return [line.strip() for line in path.read_text().splitlines() if line.strip()]


def check_functions(wanted: list[str], rust: str, waiting: set[str], shown: str) -> list[str]:
    rows = []
    for name in wanted:
        written = re.search(rf"\bfn parse_{name}\b", rust) is not None
        stub = re.search(rf"\bfn parse_{name}\b[^{{;]*\{{\s*not_yet\(", rust) is not None
        if not written and name not in waiting:
            rows.append(f"{shown}: grammar rule `{name}` has no function `parse_{name}` and is not listed as pending")
        elif stub and name not in waiting:
            rows.append(f"{shown}: `parse_{name}` is a stub but `{name}` is not listed as pending")
        elif written and not stub and name in waiting:
            rows.append(f"{shown}: `parse_{name}` is written: remove `{name}` from this file")
    return rows


def check_proofs(wanted: list[str], lean: str, waiting: set[str], shown: str) -> list[str]:
    rows = []
    for name in wanted:
        proved = re.search(rf"\btheorem parse_{name}_spec\b", lean) is not None
        if not proved and name not in waiting:
            rows.append(f"{shown}: grammar rule `{name}` has no theorem `parse_{name}_spec` and is not listed as pending")
        elif proved and name in waiting:
            rows.append(f"{shown}: `parse_{name}_spec` is proved: remove `{name}` from this file")
    return rows


def check_listed(wanted: list[str], path: Path, shown: str) -> list[str]:
    return [f"{shown}: `{name}` is not a required grammar rule" for name in listed(path) if name not in wanted]


def check_theorems(lean: str, path: Path, shown: str) -> list[str]:
    return [
        f"{shown}: required theorem `{name}` is missing from lean/Proofs"
        for name in listed(path)
        if re.search(rf"\btheorem {re.escape(name)}\b", lean) is None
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
    rust = sources(PARSER, ".rs")
    lean = sources(PROOFS, ".lean")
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
