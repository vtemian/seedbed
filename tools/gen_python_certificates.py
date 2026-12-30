"""Connect each Python action owner to a checked grammar witness in Rattle."""

from __future__ import annotations

import re

from gen_python_actions import DEDICATED, SPECS, claims, owners
from gen_python_peg import GRAMMAR, SRC, dispatch
from python_peg import read_rules, required


def projections(text: str, alias: str, predicate: str, expected: set[str]) -> dict[str, str]:
    result = {}
    for match in re.finditer(r"^pub (\w+) :([^\n]*(?:\n +[^\n]*)*)", text, re.M):
        theorem, signature = match.groups()
        rules = re.findall(rf"\b{predicate} py\.r_(\w+)", signature)
        for i, rule in enumerate(rules):
            if rule in result:
                raise ValueError(f"duplicate {alias} witness for {rule}")
            suffix = f".{i}" if len(rules) > 1 else ""
            result[rule] = f"{alias}.{theorem}{suffix}"
    if result.keys() != expected:
        raise ValueError(f"{alias} witnesses differ from actions: {sorted(result.keys() ^ expected)}")
    return result


def witnesses(groups: dict[str, tuple[str, ...]]) -> tuple[dict[str, str], dict[str, str]]:
    base = {r for rules in DEDICATED.values() for r in rules}
    result = projections((SPECS / "TokenSyntax.antt").read_text(), "tokens", "Checked", base)
    for family, rules in groups.items():
        if family in DEDICATED:
            continue
        shape = (SPECS / f"{family}Shapes.antt").read_text()
        result.update(projections(shape, f"check{family}", "Checked", set(rules)))
    syntax = (SPECS / "ForwardSyntax.antt").read_text()
    expected = projections(syntax, "forward", "Exact", set(groups["Forward"]))
    for rule, proof in expected.items():
        result[rule] = f"(_, {result[rule]}, {proof})"
    return result, expected


def evidence(family: str) -> str:
    head = f"Evidence actions.from{family} r = "
    if family == "Augmented":
        return head + "elim (aug.key r) [ | true ↦ tokens.Checked r | false ↦ ⊥ ]"
    if family in ("Keyword", "Leaf"):
        key = "route" if family == "Keyword" else "leaf"
        return head + f"elim ({key}.key r) [ | Some _ ↦ tokens.Checked r | None ↦ ⊥ ]"
    if family == "Operator":
        return head + "checkOperator.Checked r"
    key = "plan" if family == "List" else "form"
    check = f"check{family}.Checked r f"
    if family == "Forward":
        check = ("(calls : List (List Rule)) × checkForward.Checked r f calls ×\n"
                 "      forward.Exact r (forwardBody r)")
    return head + f"elim (act{family}.{key} r) [\n  | Some f ↦ {check}\n  | None ↦ ⊥\n]"


def render(source: str) -> str:
    rules = [r.name for r in required(read_rules(GRAMMAR / "python.gram"))]
    patterns = dispatch(source, set(rules))
    groups = claims(SPECS)
    owners(groups, set(rules))
    proofs, expected = witnesses(groups)
    rows = [
        "use Rattle.seedbed_python.types as rt",
        "use Rattle.seedbed_python.specs.PythonGrammar as py",
        "use Rattle.seedbed_python.specs.PythonActions as actions",
        "use Rattle.seedbed_python.specs.KeywordDispatch as route",
        "use Rattle.seedbed_python.specs.LeafRules as leaf",
        "use Rattle.seedbed_python.specs.AugmentedAssignment as aug",
        "use Rattle.seedbed_python.specs.TokenSyntax as tokens",
        "use Rattle.seedbed_python.specs.ForwardSyntax as forward",
    ]
    for family in groups:
        if family not in DEDICATED:
            if family != "Operator":
                rows.append(f"use Rattle.seedbed_python.specs.{family}Actions as act{family}")
            rows.append(f"use Rattle.seedbed_python.specs.{family}Shapes as check{family}")
    rows.append("""from Rattle.seedbed_python.types use parser-dispatch-Rule as Rule
from Rattle.seedbed_python.specs.PegSyntax use Syntax, expr, choose, none
from RattleGenerated.Prelude use List, Some, None, true, false

abbrev codeOf : (r : Rule) {code : Syntax Rule expr} → forward.Exact r code → Syntax Rule expr
codeOf _ {code} _ = code

abbrev forwardBody : Rule → Syntax Rule expr""")
    rows.extend(f"forwardBody {patterns[r]} =\n    codeOf py.r_{r} {proof}" for r, proof in expected.items())
    rows.extend(["forwardBody _ = choose none", "", "abbrev pub Evidence : actions.Family → Rule → Type 0"])
    rows.extend(evidence(f) for f in groups)
    rows.extend(["", "pub certified : (r : Rule) → Evidence (actions.owner r) r"])
    rows.extend(f"certified {patterns[name]} =\n    {proofs[name]}" for name in rules)
    return "\n".join(rows) + "\n"


if __name__ == "__main__":
    print(render((SRC / "parser/dispatch.rt").read_text()), end="")
