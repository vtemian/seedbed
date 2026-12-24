from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

from check_grammar import GRAMMAR, PARSER, ROOT, read_rules, required

TARGET = PARSER / "parser" / "dispatch.rs"
CHUNK = 24
LEAN_NAMES = {"Slice", "Option", "Result", "Parser", "Hit", "Std", "Usize", "Vec", "Tree", "Source"}
WRAPPERS = {
    "NodeId": "from_node",
    "Vec<NodeId>": "from_nodes",
    "(CmpOperator, NodeId)": "from_comparison",
    "(Vec<NodeId>, Vec<NodeId>)": "from_arguments",
    "(Option<NodeId>, NodeId)": "from_pair",
    "(Vec<Option<NodeId>>, Vec<NodeId>)": "from_pairs",
    "NameDefaultPair": "from_parameter",
    "SlashWithDefault": "from_slash_defaults",
    "StarEtc": "from_star_parameters",
    "()": "from_lookahead",
    "Operator": "from_operator",
}
SIGNATURE = re.compile(
    r"fn parse_(\w+)\(\s*_?source: &\[u8\],\s*_?state: &mut Parser,"
    r"\s*_?pos: usize,\s*_?budget: usize,\s*\) -> Step<(.+?)>\s*(?:\{|ensures\b)"
)


def camel(name: str) -> str:
    return "".join(word.capitalize() for word in name.split("_"))


def variant_name(name: str) -> str:
    text = camel(name)
    return f"{text}Rule" if text in LEAN_NAMES else text


def read_functions(target: Path) -> dict[str, tuple[str, str]]:
    found: dict[str, tuple[str, str]] = {}
    for path in sorted(target.parent.glob(f"*{target.suffix}")):
        if path == target:
            continue
        for match in SIGNATURE.finditer(path.read_text()):
            found[match.group(1)] = (path.stem, match.group(2))
    return found


def chunks(names: list[str]) -> list[list[str]]:
    count = -(-len(names) // CHUNK)
    size = -(-len(names) // count)
    return [names[start : start + size] for start in range(0, len(names), size)]


def enum_name(module: str, index: int, total: int) -> str:
    suffix = "" if total == 1 else str(index + 1)
    return f"{camel(module)}Rule{suffix}"


def render(grouped: dict[str, list[str]], functions: dict[str, tuple[str, str]]) -> str:
    groups: list[tuple[str, str, list[str]]] = []
    for module in sorted(grouped):
        parts = chunks(grouped[module])
        for index, names in enumerate(parts):
            groups.append((enum_name(module, index, len(parts)), module, names))
    modules = ", ".join(sorted(grouped))
    wrappers = ", ".join(sorted(WRAPPERS.values()))
    out = [f"use super::{{Parser, RuleValue, Step, {wrappers}, {modules}}};\n"]
    out.append("#[derive(Clone, Copy)]\npub enum Rule {")
    out.extend(f"    {camel(module)}{enum[len(camel(module)) + 4:]}({enum})," for enum, module, _ in groups)
    out.append("}\n")
    for enum, module, names in groups:
        out.append("#[derive(Clone, Copy)]\n" + f"pub enum {enum} {{")
        out.extend(f"    {variant_name(name)}," for name in names)
        out.append("}\n")
        out.append(f"impl {enum} {{")
        out.append("    pub(super) fn parse(self, source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<RuleValue> {")
        out.append("        match self {")
        for name in names:
            wrapper = WRAPPERS[functions[name][1]]
            out.append(f"            Self::{variant_name(name)} => {wrapper}({module}::parse_{name}(source, state, pos, budget)),")
        out.append("        }\n    }\n}\n")
    out.append("impl Rule {")
    out.append("    pub(super) fn parse(self, source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<RuleValue> {")
    out.append("        match self {")
    for enum, module, _ in groups:
        variant = f"{camel(module)}{enum[len(camel(module)) + 4:]}"
        out.append(f"            Self::{variant}(rule) => rule.parse(source, state, pos, budget),")
    out.append("        }\n    }\n}")
    return "\n".join(out) + "\n"


def format_rust(text: str) -> str:
    done = subprocess.run(
        ["rustfmt", "--edition", "2024", "--emit", "stdout"],
        input=text,
        capture_output=True,
        text=True,
        cwd=ROOT,
        check=False,
    )
    if done.returncode != 0:
        raise SystemExit(done.stderr)
    return done.stdout


def generate(target: Path) -> str:
    wanted = [rule.name for rule in required(read_rules(GRAMMAR / "python.gram"))]
    functions = read_functions(target)
    missing = [name for name in wanted if name not in functions]
    if missing:
        raise SystemExit("no parse function for: " + ", ".join(missing))
    unknown = [name for name in wanted if functions[name][1] not in WRAPPERS]
    if unknown:
        raise SystemExit("no result wrapper for: " + ", ".join(unknown))
    grouped: dict[str, list[str]] = {}
    for name in wanted:
        grouped.setdefault(functions[name][0], []).append(name)
    return format_rust(render(grouped, functions))


def main() -> int:
    TARGET.write_text(generate(TARGET))
    return 0


if __name__ == "__main__":
    sys.exit(main())
