from __future__ import annotations

import re
import sys

from check_grammar import GRAMMAR, ROOT
from python_peg import Node, Rule, keep, parse_rule, read_rules, required

TARGET = ROOT / "lean" / "Spec" / "Grammar.lean"
TOKENS = GRAMMAR / "Tokens"
KINDS = ROOT / "crates" / "seedbed_python" / "src" / "token.rs"
SOFT_KEYWORDS = {"match", "case", "type", "_"}
NAMED_TOKENS = {"ENDMARKER": "EndOfFile"}
NEVER_TOKENS = {"TYPE_COMMENT"}


def token_kinds() -> tuple[dict[str, str], dict[str, str]]:
    text = KINDS.read_text()
    body = text[text.index("pub enum TokenKind") :]
    body = body[: body.index("}")]
    kinds = re.findall(r"^\s*([A-Z][A-Za-z]*),", body, re.MULTILINE)
    lower = {kind.lower(): kind for kind in kinds}
    operators: dict[str, str] = {}
    names: dict[str, str] = dict(NAMED_TOKENS)
    for raw in TOKENS.read_text().splitlines():
        parts = raw.split()
        if not parts or parts[0].startswith("#"):
            continue
        kind = lower.get(parts[0].replace("_", "").lower())
        if kind is None:
            continue
        if len(parts) == 2:
            operators[parts[1].strip("'")] = kind
        else:
            names.setdefault(parts[0], kind)
    for kind in kinds:
        if kind.startswith("Kw"):
            operators[kind[2:].lower() if kind[2:] not in ("True", "False", "None") else kind[2:]] = kind
    return operators, names


class Renderer:
    def __init__(self, rules: set[str], operators: dict[str, str], names: dict[str, str]) -> None:
        self.rules = rules
        self.operators = operators
        self.names = names

    def leaf(self, item: Node) -> str:
        if item.kind == "string":
            word = item.value[1:-1]
            if item.value[0] == '"' and re.fullmatch(r"[A-Za-z_]+", word):
                if word not in SOFT_KEYWORDS:
                    raise ValueError(f"unknown soft keyword {word}")
                return f'soft (word "{word}")'
            return f"tok .{self.operators[word]}"
        if item.value in self.rules:
            return f"ref .{item.value}"
        if item.value in NEVER_TOKENS:
            return "never"
        return f"tok .{self.names[item.value]}"

    def expr(self, item: Node, name: str) -> str:
        if item.kind in ("string", "name"):
            return self.leaf(item)
        if item.kind == "cut":
            return "cut"
        if item.kind == "group":
            alts = [alt.items for alt in item.items if keep(alt.items)]
            shown = [self.sequence(alt, name) for alt in alts]
            return shown[0] if len(shown) == 1 else f"choice [{', '.join(shown)}]"
        if item.kind == "forced":
            shown = self.leaf(item.items[0])
            if not shown.startswith("tok ") or item.items[0].kind != "string":
                raise ValueError(f"{name}: only a token can be forced")
            return f"forced {shown[4:]}"
        args = " ".join(self.argument(child, name) for child in item.items)
        return f"{item.kind} {args}"

    def sequence(self, items: tuple[Node, ...], name: str) -> str:
        if len(items) == 1:
            return self.expr(items[0], name)
        return f"seq [{', '.join(self.expr(child, name) for child in items)}]"

    def argument(self, item: Node, name: str) -> str:
        shown = self.expr(item, name)
        return f"({shown})" if " " in shown else shown

    def body(self, rule: Rule) -> str:
        alts = [alt for alt in parse_rule(rule) if keep(alt)]
        rows = ["[" + ", ".join(self.expr(item, rule.name) for item in alt) + "]" for alt in alts]
        if len(rows) == 1:
            return f"def {rule.name} : Peg Rule := rule\n  [{rows[0]}]\n"
        inner = "\n  , ".join(rows)
        return f"def {rule.name} : Peg Rule := rule\n  [ {inner} ]\n"


def first_names(item: Node, nullable: set[str]) -> tuple[set[str], bool]:
    if item.kind == "name":
        return {item.value}, item.value in nullable
    if item.kind == "string":
        return set(), False
    if item.kind == "cut":
        return set(), False
    if item.kind in ("ahead", "notAhead", "forced"):
        return set(), True
    if item.kind in ("opt", "star"):
        return first_names(item.items[0], nullable)[0], True
    if item.kind == "plus":
        return first_names(item.items[0], nullable)[0], False
    if item.kind == "gather":
        return first_names(item.items[1], nullable)[0], False
    names: set[str] = set()
    empty = False
    for alt in item.items:
        found, alt_empty = first_of(list(alt.items), nullable)
        names |= found
        empty = empty or alt_empty
    return names, empty


def first_of(items: list[Node], nullable: set[str]) -> tuple[set[str], bool]:
    names: set[str] = set()
    for item in items:
        found, empty = first_names(item, nullable)
        names |= found
        if not empty:
            return names, False
    return names, True


def first_graph(parsed: dict[str, list[list[Node]]]) -> dict[str, set[str]]:
    nullable: set[str] = set()
    changed = True
    while changed:
        changed = False
        for name, alts in parsed.items():
            if name not in nullable and any(first_of(alt, nullable)[1] for alt in alts):
                nullable.add(name)
                changed = True
    graph: dict[str, set[str]] = {}
    for name, alts in parsed.items():
        names: set[str] = set()
        for alt in alts:
            names |= first_of(alt, nullable)[0]
        graph[name] = {target for target in names if target in parsed}
    return graph


def components(graph: dict[str, set[str]]) -> list[set[str]]:
    index: dict[str, int] = {}
    low: dict[str, int] = {}
    stack: list[str] = []
    found: list[set[str]] = []

    def visit(name: str) -> None:
        index[name] = low[name] = len(index)
        stack.append(name)
        for target in sorted(graph[name]):
            if target not in index:
                visit(target)
                low[name] = min(low[name], low[target])
            elif target in stack:
                low[name] = min(low[name], index[target])
        if low[name] == index[name]:
            part: set[str] = set()
            while True:
                top = stack.pop()
                part.add(top)
                if top == name:
                    break
            found.append(part)

    for name in graph:
        if name not in index:
            visit(name)
    return found


def cycles(graph: dict[str, set[str]], part: set[str], start: str) -> list[list[str]]:
    out: list[list[str]] = []

    def walk(path: list[str]) -> None:
        for target in sorted(graph[path[-1]] & part):
            if target == start:
                out.append(list(path))
            elif target not in path:
                walk([*path, target])

    walk([start])
    return out


def leaders(graph: dict[str, set[str]]) -> dict[str, str]:
    chosen: dict[str, str] = {}
    for part in components(graph):
        if len(part) > 1:
            candidates = set(part)
            for start in part:
                for cycle in cycles(graph, part, start):
                    candidates -= part - set(cycle)
            if not candidates:
                raise ValueError(f"no leader for {sorted(part)}")
            leader = min(candidates)
            chosen.update(dict.fromkeys(part, leader))
        else:
            (name,) = part
            if name in graph[name]:
                chosen[name] = name
    return chosen


def may_stay(item: Node, rules: set[str]) -> bool:
    if item.kind == "name":
        return item.value in rules
    if item.kind in ("string", "forced"):
        return False
    if item.kind in ("cut", "opt", "star", "ahead", "notAhead"):
        return True
    if item.kind in ("plus", "gather"):
        return may_stay(item.items[-1], rules)
    return any(all(may_stay(child, rules) for child in alt.items) for alt in item.items if keep(alt.items))


def left_calls(item: Node, rules: set[str]) -> set[str]:
    if item.kind == "name":
        return {item.value} & rules
    if item.kind in ("string", "forced", "cut"):
        return set()
    if item.kind == "gather":
        found = left_calls(item.items[1], rules)
        return found | left_calls(item.items[0], rules) if may_stay(item.items[1], rules) else found
    if item.kind in ("opt", "star", "plus", "ahead", "notAhead"):
        return left_calls(item.items[0], rules)
    found: set[str] = set()
    for alt in item.items:
        if keep(alt.items):
            found |= left_calls_of(alt.items, rules)
    return found


def left_calls_of(items: tuple[Node, ...] | list[Node], rules: set[str]) -> set[str]:
    found: set[str] = set()
    for item in items:
        found |= left_calls(item, rules)
        if not may_stay(item, rules):
            break
    return found


def ranks(rules: list[Rule], chosen: dict[str, str]) -> dict[tuple[str, bool], int]:
    names = {rule.name for rule in rules}
    lead = {name: chosen.get(name) for name in names}
    calls = {
        rule.name: set().union(*(left_calls_of(alt, names) for alt in parse_rule(rule) if keep(alt)))
        for rule in rules
    }

    def seeded(name: str, mode: bool, other: str) -> bool:
        return (lead[name] == name and other == name) or (mode and lead[name] == other)

    def after(name: str, mode: bool, other: str) -> bool:
        found = lead[other]
        return found is not None and seeded(name, mode, found)

    edges = {
        (name, mode): [(other, after(name, mode, other)) for other in calls[name] if not seeded(name, mode, other)]
        for name in names
        for mode in (False, True)
    }
    found: dict[tuple[str, bool], int] = {}
    order = sorted(edges)
    while len(found) < len(order):
        ready = [key for key in order if key not in found and all(edge in found for edge in edges[key])]
        if not ready:
            raise ValueError("a rule can call itself at the same position without a seed")
        for key in ready:
            found[key] = max((found[edge] + 1 for edge in edges[key]), default=0)
    return found


def rank_of(rules: list[Rule], found: dict[tuple[str, bool], int]) -> str:
    rows: list[str] = []
    for rule in rules:
        plain, seeded = found[(rule.name, False)], found[(rule.name, True)]
        if plain == seeded:
            rows.append(f"  | .{rule.name}, _ => {plain}")
        else:
            rows.append(f"  | .{rule.name}, false => {plain}")
            rows.append(f"  | .{rule.name}, true => {seeded}")
    return "def Rule.rank : Rule → Bool → Nat\n" + "\n".join(rows) + "\n"


def advancing(rules: list[Rule]) -> set[str]:
    names = {rule.name for rule in rules}
    alts = {rule.name: [alt for alt in parse_rule(rule) if keep(alt)] for rule in rules}
    found = set(names)
    while True:
        staying = names - found
        kept = {
            name
            for name in found
            if not any(all(may_stay(item, staying) for item in alt) for alt in alts[name])
        }
        if kept == found:
            return found
        found = kept


def target(name: str | None) -> str:
    return "none" if name is None else f"some .{name}"


def leader_of(rules: list[Rule], chosen: dict[str, str]) -> str:
    rows = [f"  | .{rule.name} => {target(chosen.get(rule.name))}" for rule in rules]
    return "def Rule.leader : Rule → Option Rule\n" + "\n".join(rows) + "\n"


def flags(name: str, rules: list[Rule], marked: set[str]) -> str:
    rows = [f"  | .{rule.name} => {'true' if rule.name in marked else 'false'}" for rule in rules]
    return f"def Rule.{name} : Rule → Bool\n" + "\n".join(rows) + "\n"


def render() -> str:
    every = read_rules(GRAMMAR / "python.gram")
    rules = required(every)
    names = {rule.name for rule in rules}
    operators, token_names = token_kinds()
    renderer = Renderer(names, operators, token_names)
    bodies = [renderer.body(rule) for rule in rules]
    graph = first_graph({rule.name: parse_rule(rule) for rule in every})
    chosen = leaders(graph)
    parts = [
        "import Spec.Peg\n\nnamespace Spec\n\ninductive Rule where\n",
        "".join(f"  | {rule.name}\n" for rule in rules),
        "  deriving DecidableEq, Repr\n\nnamespace Body\n\nopen Peg\n\n",
        "\n".join(bodies),
        "\nend Body\n\ndef Rule.body : Rule → Peg Rule\n",
        "".join(f"  | .{rule.name} => Body.{rule.name}\n" for rule in rules),
        "\n",
        flags("leftRecursive", rules, {name for name, lead in chosen.items() if name == lead} & names),
        "\n",
        leader_of(rules, chosen),
        "\n",
        flags("memoised", rules, {rule.name for rule in rules if rule.memo}),
        "\ndef Rule.all : List Rule :=\n  [ ",
        "\n  , ".join(f".{rule.name}" for rule in rules),
        " ]\n\ndef Rule.count : Nat := Rule.all.length\n\n",
        rank_of(rules, ranks(rules, chosen)),
        "\n",
        flags("advances", rules, advancing(rules)),
        "\nend Spec\n",
    ]
    return "".join(parts)


def main() -> int:
    TARGET.write_text(render())
    return 0


if __name__ == "__main__":
    sys.exit(main())
