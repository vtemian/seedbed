import native_choices
import native_wrappers

PREFIX = {
    "function_returns": ("definition", "rarrow", "parse_expression"),
    "raise_cause": ("statement", "kw_from", "parse_expression"),
    "assert_message": ("statement", "comma", "parse_expression"),
    "parse_annotation": ("parameter", "colon", "parse_expression"),
    "parse_star_annotation": ("parameter", "colon", "parse_star_expression"),
    "parse_default": ("parameter", "equal", "parse_expression"),
    "parse_guard": ("pattern", "kw_if", "parse_named_expression"),
    "parse_type_param_bound": ("type_param", "colon", "parse_expression"),
    "parse_type_param_default": ("type_param", "equal", "parse_expression"),
    "parse_type_param_starred_default": ("type_param", "equal", "parse_star_expression"),
}

SUFFIX = {
    "expression_without_walrus": ("expression", "colon_equal", "parse_expression"),
    "single_slice": ("expression", "comma", "parse_slice"),
    "single_star_target": ("target", "comma", "parse_star_target"),
}

CLOSED = {
    "class_head": ("pattern", (None, "lpar"), "parse_name_or_attr"),
    "decorator": ("compound", ("at", "newline"), "parse_named_expression"),
    "parse_group": ("expression", ("lpar", "rpar"), "group_inner"),
    "parse_group_pattern": ("pattern", ("lpar", "rpar"), "parse_pattern"),
    "parenthesized_target": ("target", ("lpar", "rpar"), "parse_target_with_star_atom"),
    "del_parenthesized": ("target", ("lpar", "rpar"), "parse_del_target"),
}

ARGS = "word_code project.tree-NodeId"

HEADER = """from Prim.Native.Nat use ℕ, ◌≤◌
use ml.SeedbedPython.Types as model
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Actions use NativeStep
from Rattle.seedbed_python.specs.Arena use word_code
from Rattle.seedbed_python.specs.ColdMemo use Ready
from Rattle.seedbed_python.specs.Edges use prefix, reject, close
from Rattle.seedbed_python.specs.NamedExpr use Expr, Enabled as Named
from Rattle.seedbed_python.specs.Guarded use Plan, Domain, Claim, leaf, depth, prove
from Rattle.seedbed_python.specs.StarEntry use Enabled
from Rattle.seedbed_python.specs.YieldExpr use group
from Rattle.seedbed_python.specs.Ordered use Evidence
from RattleGenerated.Prelude use List
from std.Path use refl
"""

DOMAINS = """
abbrev pub Star : Domain
Star xs old i d = (f : ℕ) × Enabled f xs old i d

abbrev pub Group : Domain
Group xs old i d = (f : ℕ) × (group f).1 xs old i d
"""


def condition(child, limits):
    if child == "parse_expression":
        return "Expr", "expr ready.0 ready.1"
    if child == "parse_star_expression":
        return "Star", "star ready.0 ready.1"
    if child == "parse_named_expression":
        return "Named", "named ready"
    if child == "group_inner":
        return "Group", "emission ready.0 ready.1"
    if child == "parse_name_or_attr":
        return "(λ _ _ _ _. Unit {0})", "model"
    if child in {"parse_star_target", "parse_target_with_star_atom", "parse_del_target"}:
        tag = child.removeprefix("parse_")
        return f"(λ xs old i d. Ready old i d model.Memoized-{tag}-con)", "lookup ready"
    return f"(λ xs old i d. d ≤ {limits[child]})", "ordered ready"


def render(rules, index, limits):
    imports = {}
    blocks = []

    def symbol(key):
        module, name, _ = index[key]
        alias = imports.setdefault(module, f"source{len(imports)}")
        return f"{alias}.{name}"

    for name, (module, token, child) in rules.items():
        key = f"{module}.{name}"
        fn = symbol(key)
        eq = "refl" if index[key][2] else f"(λ j src s p d. {symbol(key + '.eq_def')} src s p d j)"
        op = symbol(native_wrappers.resolve(index, module, child))
        arg = f"{op} {condition(child, limits)[0]}"
        if name in CLOSED:
            opening, closing = token
            plan = f"close model.TokenKind-{closing}-con {arg}"
            if opening:
                plan = f"prefix model.TokenKind-{opening}-con ({plan})"
        else:
            k = f"model.TokenKind-{token}-con"
            plan = f"prefix {k} (leaf {ARGS} {arg})" if name in PREFIX else f"reject {k} {arg}"
        if name.startswith("parse_"):
            plan = f"depth {ARGS} ({plan})"
        blocks.append(f"""
abbrev pub {name}-plan : Plan {ARGS}
{name}-plan = {plan}

abbrev pub {name} : Evidence
{name} = Claim {ARGS} {fn} {name}-plan.1

pub edge_{name} : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : NativeStep) →
    {name}-plan.2 xs old new i d r → {name} xs old new i d r
edge_{name} = prove {ARGS} {fn} {name}-plan {eq}
""")
    return HEADER + "".join(f"use ml.{m} as {a}\n" for m, a in imports.items()) + DOMAINS + "".join(blocks)


def closed_evidence(opening, child, proof, call):
    missing = "-then-not-at-2" if opening else "-then-not-at"
    tail = {missing: "inr (grind default_tactic)", "": "inl (grind default_tactic)"}
    paths = call(child, tail, f"(known.{child}-found.ensures.{proof})")
    facts = {key: f"(λ ready. {term})" for key, term in paths.items()}
    if opening:
        facts = {"-then-not-at": "(inr (grind default_tactic))"} | {
            key: f"(inl (grind default_tactic, {term}))" for key, term in facts.items()}
    return facts


def evidence(name, child, limits, call):
    proof = condition(child, limits)[1]
    if name in PREFIX:
        facts = {"-then-not-at": "(inr (grind default_tactic))",
                 "": f"(inl (grind default_tactic, λ ready. known.{child}.ensures.{proof}))"}
        return native_choices.descending(facts) if name.startswith("parse_") else facts
    if name in CLOSED:
        opening, _ = CLOSED[name][1]
        facts = closed_evidence(opening, child, proof, call)
        return native_choices.descending(facts) if name.startswith("parse_") else facts
    tail = dict.fromkeys(("-then-at", ""), "(grind default_tactic)")
    paths = call(child, tail, f"(known.{child}-found.ensures.{proof})")
    return {key: f"(λ ready. {term})" for key, term in paths.items()}


def attach(target, draft, paths, signature, call):
    rules = PREFIX | SUFFIX | CLOSED
    limits = native_wrappers.limits(native_wrappers.bodies(target))
    calls = {name: (module, [child]) for name, (module, _, child) in rules.items()}
    index = native_wrappers.declarations(draft, calls)
    (target / "specs/EdgeRules.antt").write_text(render(rules, index, limits))
    for name, (module, _, child) in rules.items():
        header = signature(name)
        if name in {"single_star_target", "expression_without_walrus", "parenthesized_target"}:
            header = header.removeprefix("pub(super) ")
        elif not name.startswith("parse_"):
            header = f"fn {name}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
        facts = evidence(name, child, limits, call)
        paths(target, f"parser/{module}", name, header, "EdgeRules", name, "edge_" + name,
              tuple(k for k in facts if k), native_wrappers.ARGUMENTS, recursive=True, evidence=facts, label="edge")
