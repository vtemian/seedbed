import native_choices
import native_wrappers

NODES = {
    "starred": ("expression", "parse_bitwise_or", "star", "star"),
    "awaited": ("expression", "parse_primary", "await_node", "kw_await"),
    "parse_starred_expression": ("argument", "parse_expression", "star", "star"),
    "expression_statement": ("statement", "parse_star_expressions", "statement", None),
    "parse_yield_stmt": ("statement", "parse_yield_expr", "statement", None),
}

CHOICES = {
    "star_expression_raw": ("starred", "parse_expression"),
    "await_primary_raw": ("awaited", "parse_primary"),
}

FORWARDS = {"parse_await_primary": "await_primary_raw"}
PARAMS = "word_code project.tree-NodeId"

HEADER = """from Prim.Native.Nat use ℕ, ◌≤◌
use ml.SeedbedPython.Types as model
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Actions use NativeStep
from Rattle.seedbed_python.specs.Arena use word_code
from Rattle.seedbed_python.specs.BuildNode use prefix, direct, star, await_node, statement
from Rattle.seedbed_python.specs.ColdMemo use Ready
from Rattle.seedbed_python.specs.Guarded use Plan, Domain, Claim, alt, leaf, depth, prove
from Rattle.seedbed_python.specs.Ordered use Evidence
from Rattle.seedbed_python.specs.PrimaryEntry use Available as Primary
from RattleGenerated.Prelude use List
"""


def rules():
    return ({name: (module, [child]) for name, (module, child, _, _) in NODES.items()}
            | {name: ("expression", arms) for name, arms in CHOICES.items()}
            | {name: ("expression", [child]) for name, child in FORWARDS.items()})


def condition(name, bounds):
    if name in NODES or name in CHOICES:
        return f"{name}-plan.1", "built"
    if name == "parse_primary":
        return "Primary", "primary 0"
    if name in bounds:
        return f"(λ xs old i d. d ≤ {bounds[name]})", "ordered"
    if name.removeprefix("parse_") in native_wrappers.MEMO["expression"]:
        tag = name.removeprefix("parse_")
        return f"(λ xs old i d. Ready old i d model.Memoized-{tag}-con)", "lookup"
    raise ValueError(f"unknown node rule {name}")


def render(index, bounds):
    imports = {}
    blocks = []

    def symbol(key):
        module, name, _ = index[key]
        alias = imports.setdefault(module, f"source{len(imports)}")
        return f"{alias}.{name}"

    for name, (module, children) in rules().items():
        key = f"{module}.{name}"
        fn = symbol(key)
        eq = symbol(key + ".eq_def")

        def arm(child):
            op = symbol(native_wrappers.resolve(index, module, child))
            return f"{op} {condition(child, bounds)[0]}"

        if name in NODES:
            _, child, kind, token = NODES[name]
            plan = f"direct {arm(child)} {kind}"
            if token:
                plan = f"prefix {arm(child)} {kind} model.TokenKind-{token}-con"
        elif name in CHOICES:
            a, b = children
            plan = f"alt {PARAMS} {arm(a)} (leaf {PARAMS} {arm(b)})"
        else:
            plan = f"leaf {PARAMS} {arm(children[0])}"
        if name.startswith("parse_"):
            plan = f"depth {PARAMS} ({plan})"
        blocks.append(f"""
abbrev pub {name}-plan : Plan {PARAMS}
{name}-plan = {plan}

abbrev pub {name} : Evidence
{name} = Claim {PARAMS} {fn} {name}-plan.1

pub build_{name} : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : NativeStep) →
    {name}-plan.2 xs old new i d r → {name} xs old new i d r
build_{name} = prove {PARAMS} {fn} {name}-plan (λ k src s p d. {eq} src s p d k)
""")
    return HEADER + "".join(f"use ml.{m} as {a}\n" for m, a in imports.items()) + "".join(blocks)


def evidence(name, bounds, call, choice, *, proof=None):
    if name in NODES:
        _, child, _, token = NODES[name]
        arg = "(ready (grind default_tactic))" if token else "ready"
        contract = proof or condition(child, bounds)[1]
        paths = call(child, "known.finish.ensures.model", f"(known.{child}-found.ensures.{contract} {arg})")
        if token:
            paths = {k: f"inl (grind default_tactic, {v})" for k, v in paths.items()}
            paths["-then-not-at"] = "inr (grind default_tactic)"
        paths = {k: f"(λ ready. {v})" for k, v in paths.items()}
    elif name in CHOICES:
        a, b = CHOICES[name]
        paths = choice(a, f"known.{b}.ensures.{condition(b, bounds)[1]}", f"known.{a}-found.ensures.built")
    else:
        paths = {"": f"known.{FORWARDS[name]}.ensures.built"}
    return native_choices.descending(paths) if name.startswith("parse_") else paths


def attach(target, draft, paths, signature, call, choice):
    limit = native_wrappers.limits(native_wrappers.bodies(target))
    index = native_wrappers.declarations(draft, rules())
    (target / "specs/NodeCalls.antt").write_text(render(index, limit))
    for name, (module, _) in rules().items():
        sig = signature(name)
        if name in {"starred", "awaited"}:
            sig = f"fn {name}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"
        if name == "expression_statement":
            sig = sig.removeprefix("pub(super) ")
        facts = evidence(name, limit, call, choice)
        paths(target, f"parser/{module}", name, sig, "NodeCalls", name, "build_" + name,
              tuple(k for k in facts if k), native_wrappers.ARGUMENTS, recursive=True, evidence=facts, label="built")
