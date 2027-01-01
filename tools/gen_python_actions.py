"""Generate exhaustive Rattle proofs for the Python grammar action dispatcher."""

from __future__ import annotations

import re
from pathlib import Path

from gen_python_peg import GRAMMAR, SRC, dispatch
from python_peg import read_rules, required

SPECS = SRC.parent / "specs"
DEDICATED = {
    "Keyword": ("pass_stmt", "break_stmt", "continue_stmt"),
    "Leaf": ("t_lookahead", "func_type_comment"),
    "Augmented": ("augassign",),
}
MODULES = {"Keyword": "KeywordAgreement", "Leaf": "LeafRules", "Augmented": "AugmentedAssignment"}
WITH_SOURCE = {"Concat", "Field", "Format", "Fragment", "Joined"}
WITHOUT_TOKENS = {"Leaf", "Augmented", "Forward", "List", "Parameter"}


def claims(specs: Path) -> dict[str, tuple[str, ...]]:
    result = DEDICATED.copy()
    for path in sorted(specs.glob("*Shapes.antt")):
        family = path.stem.removesuffix("Shapes")
        if family in result or not (specs / f"{family}Actions.antt").is_file():
            raise ValueError(f"unrecognized action family {family}")
        rules = re.findall(r"\bChecked py\.r_(\w+)", path.read_text())
        if not rules:
            raise ValueError(f"no checked rules in {path.name}")
        result[family] = tuple(rules)
    for path in specs.glob("*Actions.antt"):
        if path.name != "PythonActions.antt" and path.stem.removesuffix("Actions") not in result:
            raise ValueError(f"no shape checks for {path.name}")
    return result


def owners(groups: dict[str, tuple[str, ...]], expected: set[str]) -> dict[str, str]:
    result = {}
    for family, rules in groups.items():
        for rule in rules:
            if rule in result:
                raise ValueError(f"duplicate action for {rule} in {result[rule]} and {family}")
            result[rule] = family
    if result.keys() != expected:
        raise ValueError(f"actions differ from grammar: {sorted(result.keys() ^ expected)}")
    return result


def layer(family: str) -> str:
    args = " src xs" if family in WITH_SOURCE else "" if family in WITHOUT_TOKENS else " xs"
    return f"act{family}.actions{args}"


def include(family: str) -> str:
    if family == "Augmented":
        return "includeIf fromAugmented (actAugmented.key r)"
    if family == "Keyword":
        test = "route.key"
    else:
        field = "key" if family == "Leaf" else "plan" if family in ("List", "Operator") else "form"
        test = f"act{family}.{field}"
    return f"includeIf from{family} (present ({test} r))"


def chain(calls: list[str], final: str) -> str:
    return "    " + " (\n    ".join([*calls, final]) + ")" * len(calls)


def render(source: str) -> str:
    rules = [r.name for r in required(read_rules(GRAMMAR / "python.gram"))]
    patterns = dispatch(source, set(rules))
    groups = claims(SPECS)
    selected = owners(groups, set(rules))
    rows = [
        "use Rattle.seedbed_python.types as rt",
        "use Rattle.seedbed_python.specs.Ast as ast",
        "use Rattle.seedbed_python.specs.KeywordDispatch as route",
        "use Rattle.seedbed_python.specs.OneToken as one",
    ]
    for family in groups:
        module = MODULES.get(family, family + "Actions")
        rows.append(f"use Rattle.seedbed_python.specs.{module} as act{family}")
    rows.append("""from Rattle.seedbed_python.types use parser-dispatch-Rule as Rule, token-Token as Token
from Rattle.seedbed_python.specs.Grammar use Action
from RattleGenerated.Prelude use Bool, List, Option, Some, None, true, false, ℕ, refl, ◌≡◌
from std.List use [], ◌∷◌
from std.Path use sym, ◌∙◌

pub data Family : Type 0 where""")
    rows.extend(f"    from{family} : Family" for family in groups)
    rows.extend(["", "abbrev pub owner : Rule → Family"])
    rows.extend(f"owner {patterns[name]} = from{selected[name]}" for name in rules)
    rows.append("""
abbrev present : {A : Type 0} → Option A → Bool
present (Some _) = true
present None = false

abbrev includeIf : Family → Bool → List Family → List Family
includeIf f true fs = f ∷ fs
includeIf _ false fs = fs

abbrev pub owners : Rule → List Family
owners r =""")
    rows.append(chain([include(f) for f in groups], "[]"))
    rows.extend(["", "pub unique : (r : Rule) → owners r ≡ [ owner r ]"])
    rows.extend(f"unique {patterns[name]} = refl" for name in rules)
    rows.extend(["", "abbrev pub apply : Family → List ℕ → List Token → Action ast.Value → Action ast.Value"])
    rows.extend(f"apply from{family} src xs = {layer(family)}" for family in groups)
    rows.append("""
abbrev pub rest : List ℕ → List Token → Action ast.Value → Action ast.Value
rest src xs next =""")
    rows.append(chain([layer(f) for f in groups if f not in DEDICATED], "next"))
    rows.append("""
abbrev pub stack : List ℕ → List Token → Action ast.Value → Action ast.Value
stack src xs next = one.actions xs (actAugmented.actions (rest src xs next))

abbrev pub fallback : Action ast.Value
fallback _ _ _ _ = ast.none

abbrev pub action : List ℕ → List Token → Action ast.Value
action src xs = stack src xs fallback

pub routed : (r : Rule) (src : List ℕ) (xs : List Token) (next other : Action ast.Value) →
    stack src xs next r ≡ apply (owner r) src xs other r""")
    rows.extend(f"routed {patterns[name]} _ _ _ _ = refl" for name in rules)
    rows.append("""
pub total : (src : List ℕ) (xs : List Token) (next : Action ast.Value) → stack src xs next ≡ action src xs
total src xs next i r = (routed r src xs next fallback ∙ sym (routed r src xs fallback fallback)) i""")
    return "\n".join(rows) + "\n"


if __name__ == "__main__":
    print(render((SRC / "parser/dispatch.rt").read_text()), end="")
