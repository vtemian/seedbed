from __future__ import annotations

import re
import sys

from check_grammar import GRAMMAR, ROOT
from python_peg import (
    NEVER_TOKENS, SOFT_KEYWORDS, Node, Rule, advancing, keep, parse_rule, ranks,
    read_rules, recursion_leaders, required, token_kinds,
)

TARGET = ROOT / "lean" / "Spec" / "Grammar.lean"
TOKENS = GRAMMAR / "Tokens"
KINDS = ROOT / "crates" / "seedbed_python" / "src" / "token.rs"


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
    operators, token_names = token_kinds(KINDS.read_text(), TOKENS.read_text())
    renderer = Renderer(names, operators, token_names)
    bodies = [renderer.body(rule) for rule in rules]
    chosen = recursion_leaders(every)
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
