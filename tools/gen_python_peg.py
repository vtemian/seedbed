"""Render the pinned CPython grammar over Rattle's token and rule types."""

from __future__ import annotations

import re
from pathlib import Path

from python_peg import (
    NEVER_TOKENS, SOFT_KEYWORDS, Node, Rule, keep, parse_rule, ranks,
    read_rules, recursion_leaders, required, token_kinds,
)

ROOT = Path(__file__).resolve().parents[1]
GRAMMAR = ROOT / "crates/seedbed_python/grammar"
SRC = ROOT / "rattle/python/src"
HEADER = """use Rattle.seedbed_python.types as rt
from Rattle.seedbed_python.types use parser-dispatch-Rule as Rule, token-Token as Token
from Rattle.seedbed_python.specs.Keywords use codes
from Rattle.seedbed_python.specs.PegBounds use may_stay
from Rattle.seedbed_python.specs.PegRank use check
from Rattle.seedbed_python.specs.PegTermination use front
from Rattle.seedbed_python.specs.PegSyntax use
    Syntax, expr, atom, soft, ref, opt, loop, separated, ahead, group, choose,
    end, next, commit, none, alternative
from RattleGenerated.Prelude use Bool, Option, Some, None, false, true, eqb, refl, ℕ, ◌≡◌
"""


def dispatch(source: str, expected: set[str]) -> dict[str, str]:
    result: dict[str, str] = {}
    outer = source.split("pub enum Rule {", 1)[1].split("\n}", 1)[0]
    families = re.findall(r"(\w+)\((\w+)\),", outer)
    calls = source.split("impl Rule {", 1)[1].split("\n}", 1)[0]
    arguments = r"\(\s*source,\s*state,\s*pos,\s*budget,?\s*\)"
    delegates = re.findall(r"Self::(\w+)\(rule\)\s*=>\s*rule\.parse" + arguments, calls)
    if delegates != [tag for tag, _ in families] or len(delegates) != calls.count("Self::"):
        raise ValueError("unrecognized outer rule dispatch")
    for tag, family in families:
        if family.replace("Rule", "") != tag:
            raise ValueError(f"{tag} does not name {family}")
        body = source.split(f"impl {family} {{", 1)[1].split("\n}", 1)[0]
        variants = source.split(f"pub enum {family} {{", 1)[1].split("\n}", 1)[0]
        arms = re.findall(r"Self::(\w+)\s*=>[\s{]*from_\w+\(\s*(\w+)::parse_(\w+)" + arguments, body)
        if len(arms) != body.count("Self::") or [a[0] for a in arms] != re.findall(r"(\w+),", variants):
            raise ValueError(f"unrecognized dispatch in {family}")
        for variant, module, name in arms:
            if module.title().replace("_", "") != tag.rstrip("0123456789"):
                raise ValueError(f"{family}.{variant} calls into {module}")
            if variant.removesuffix("Rule") != name.title().replace("_", ""):
                raise ValueError(f"{family}.{variant} calls parse_{name}")
            if name in result:
                raise ValueError(f"duplicate dispatch for {name}")
            result[name] = f"(rt.parser-dispatch-Rule.{tag} rt.parser-dispatch-{family}.{variant})"
    if result.keys() != expected or len(set(result.values())) != len(result):
        raise ValueError(f"dispatch differs from grammar: {sorted(result.keys() ^ expected)}")
    return result


class Renderer:
    def __init__(self, names: set[str], kinds: str, tokens: str) -> None:
        self.names = names
        self.spellings, self.tokens = token_kinds(kinds, tokens)
        self.used: set[str] = set()

    def leaf(self, item: Node, forced: bool = False) -> str:
        if item.kind == "string":
            word = item.value[1:-1]
            if item.value.startswith('"') and re.fullmatch(r"[A-Za-z_]+", word):
                if forced or word not in SOFT_KEYWORDS:
                    raise ValueError(f"unexpected soft keyword {word}")
                return f'(soft (codes "{word}"))'
            kind = self.spellings[word]
        elif forced or item.kind != "name":
            raise ValueError(f"expected a terminal, got {item}")
        elif item.value in self.names:
            return f"(ref r_{item.value})"
        elif item.value in NEVER_TOKENS:
            return "(choose none)"
        else:
            kind = self.tokens[item.value]
        self.used.add(kind)
        return f"(atom is_{kind} {'true' if forced else 'false'})"

    def expr(self, item: Node) -> str:
        if item.kind == "cut":
            raise ValueError("cut must be a sequence item")
        if item.kind in ("name", "string"):
            return self.leaf(item)
        if item.kind == "forced":
            return self.leaf(item.items[0], forced=True)
        if item.kind == "group":
            return self.choice([alt.items for alt in item.items if keep(alt.items)], outer=False)
        op = {
            "opt": "opt", "star": "loop false", "plus": "loop true", "gather": "separated",
            "ahead": "ahead true", "notAhead": "ahead false",
        }[item.kind]
        return f"({op} {' '.join(self.expr(child) for child in item.items)})"

    def sequence(self, items: tuple[Node, ...], outer: bool) -> str:
        if not outer and len(items) == 1:
            return self.expr(items[0])
        tail = "end"
        for item in reversed(items):
            tail = f"(commit {tail})" if item.kind == "cut" else f"(next {self.expr(item)} {tail})"
        return f"(group {tail})"

    def choice(self, alts: list[tuple[Node, ...]], outer: bool) -> str:
        # Only the outer choice always records both the alternative index and the sequence.
        if not outer and len(alts) == 1:
            return self.sequence(alts[0], outer)
        tail = "none"
        space = "\n    " if outer else " "
        for alt in reversed(alts):
            tail = f"(alternative {self.sequence(alt, outer)}{space}{tail})"
        return f"(choose{space}{tail})"

    def body(self, rule: Rule) -> str:
        return self.choice([tuple(alt) for alt in parse_rule(rule) if keep(alt)], outer=True)

    def predicates(self) -> list[str]:
        rows = []
        for kind in sorted(self.used):
            rows.extend([f"abbrev is_{kind} : Token → Bool",
                         f"is_{kind} t = elim t.kind [ | rt.token-TokenKind.{kind} ↦ true | _ ↦ false ]", ""])
        return rows


def render(source: str) -> str:
    every = read_rules(GRAMMAR / "python.gram")
    rules = required(every)
    names = {rule.name for rule in rules}
    if len(names) != len(rules):
        raise ValueError("duplicate grammar rule")
    cases = dispatch(source, names)
    renderer = Renderer(names, (SRC / "token.rt").read_text(), (GRAMMAR / "Tokens").read_text())
    bodies = {r.name: renderer.body(r) for r in rules}
    leaders = recursion_leaders(every)
    order = ranks(rules, leaders)
    rows = [HEADER, *renderer.predicates()]
    for name in bodies:
        rows.extend([f"abbrev pub r_{name} : Rule", f"r_{name} = {cases[name]}", ""])
    rows.extend(["abbrev pub count : ℕ", f"count = {len(rules)}", "", "abbrev pub index : Rule → ℕ"])
    rows.extend(f"index {cases[name]} = {i}" for i, name in enumerate(bodies))
    rows.extend(["", "abbrev pub equal : Rule → Rule → Bool", "equal a b = eqb (index a) (index b)"])
    rows.extend(["", "abbrev pub leader : Rule → Option Rule"])
    rows.extend(f"leader {cases[n]} = Some r_{leaders[n]}" for n in bodies if n in leaders)
    rows.extend(["leader _ = None", "", "abbrev pub left : Rule → Bool"])
    rows.extend(f"left {cases[n]} = true" for n in bodies if leaders.get(n) == n)
    rows.extend(["left _ = false", "", "abbrev pub rank : Rule → Bool → ℕ"])
    for name in bodies:
        plain, seeded = order[name, False], order[name, True]
        if plain == seeded:
            rows.append(f"rank {cases[name]} _ = {plain}")
        else:
            rows.extend([f"rank {cases[name]} false = {plain}", f"rank {cases[name]} true = {seeded}"])
    rows.extend(["", "abbrev pub body : Rule → Syntax Rule expr"])
    rows.extend(f"body {cases[name]} = {tree}" for name, tree in bodies.items())
    rows.extend(["", "pub advancing : (r : Rule) → may_stay (λ _. false) (body r) ≡ false",
                 "unfolding may_stay"])
    rows.extend(f"advancing {cases[name]} = refl" for name in bodies)
    rows.extend(["", "pub ranked : (r : Rule) →",
                 "    check index left leader rank count body r false ≡ true ×",
                 "    check index left leader rank count body r true ≡ true",
                 "unfolding front may_stay"])
    rows.extend(f"ranked {cases[name]} = (refl, refl)" for name in bodies)
    return "\n".join(rows) + "\n"


if __name__ == "__main__":
    print(render((SRC / "parser/dispatch.rt").read_text()), end="")
