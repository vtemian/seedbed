from graphlib import TopologicalSorter

import native_choices
import port_chunks
import port_runtime

WRAPPERS = (
    "argument parse_kwarg_or_starred named_keyword parse_starred_expression",
    "compound parse_except_block except_type except_named except_types except_bare",
    "compound parse_except_star_block except_star_type except_star_named except_star_types",
    "display parse_slice slice_range parse_named_expression",
    "expression parse_star_expressions star_expressions_body",
    "expression parse_named_expression parse_assignment_expression expression_without_walrus",
    "expression parse_conjunction conjunction_raw",
    "expression parse_inversion inversion_raw",
    "expression parse_comparison compare",
    "expression parse_factor factor_raw",
    "expression parse_power power_operator",
    "expression parse_await_primary await_primary_raw",
    "expression parse_slices single_slice slices_tuple",
    "expression parse_yield_expr yield_from yield_value",
    "expression parse_expressions expressions_tuple expressions_single parse_expression",
    "expression parse_star_named_expression starred parse_named_expression",
    "lambda parse_lambda_params parse_lambda_parameters",
    "lambda parse_lambda_parameters slash_no_default_parameters slash_with_default_parameters plain_parameters defaulted_parameters star_parameters",
    "parameter parse_params parse_parameters",
    "parameter parse_parameters parameters_body",
    "pattern parse_subject_expr subject_tuple parse_named_expression",
    "pattern parse_patterns patterns_sequence parse_pattern",
    "pattern parse_pattern parse_as_pattern parse_or_pattern",
    "pattern parse_sequence_pattern bracket_sequence parenthesized_sequence",
    "pattern parse_maybe_star_pattern parse_star_pattern parse_pattern",
    "pattern parse_class_pattern class_without_arguments class_positional class_keywords class_positional_keywords",
    "statement parse_compound_stmt compound_function_def compound_if compound_class_def compound_with compound_for compound_try compound_while parse_match_stmt",
    "statement parse_annotated_rhs parse_yield_expr parse_star_expressions",
    "string parse_tstring tstring_raw",
    "target parse_star_targets single_star_target star_targets_tuple",
    "type_param parse_type_param type_var type_var_tuple param_spec",
)

ARGUMENTS = ("source.now", "state.old", "state.new", "pos", "budget")


def bodies(target):
    sources = {}
    rules = {}
    for entry in WRAPPERS:
        module, name, *children = entry.split()
        file = f"parser/{module}"
        if file not in sources:
            sources[file] = port_runtime.erase(file, (target / f"src/{file}.rt").read_text())
        native_choices.check_body(sources[file], name, children)
        if name in rules:
            raise ValueError(f"duplicate parser wrapper {name}")
        rules[name] = module, children
    return rules


def limits(rules):
    graph = {name: set(children) & rules.keys() for name, (_, children) in rules.items()}
    result = {"parse_star_pattern": None}
    for name in TopologicalSorter(graph).static_order():
        bounds = [result.get(child, -1) for child in rules[name][1]]
        result[name] = min((n + 1 for n in bounds if n is not None), default=None)
    return result


def declarations(draft, rules):
    names = {n for name, (_, children) in rules.items() for n in [name, *children]}
    result = {}
    files = [draft / f"SeedbedPython.FunsPart{i:03d}.jsonl" for i in (1, 22, 23, 24)]
    files.extend(sorted(draft.glob("Proofs.Parser.*.jsonl")))
    for file in files:
        for row in port_chunks.rows(file):
            key = row.get("lean") or ""
            if not key.startswith("seedbed_python.parser."):
                continue
            key = key.removeprefix("seedbed_python.parser.")
            if key.removesuffix(".eq_def").split(".")[-1] not in names:
                continue
            if row["kind"] != ("thm" if key.endswith(".eq_def") else "def"):
                continue
            if key in result:
                raise ValueError(f"ambiguous parser declaration {key}")
            result[key] = file.stem, row["name"], row["sig"].startswith("abbrev pub ")
    return result


def resolve(index, module, name):
    key = f"{module}.{name}"
    if key in index:
        return key
    matches = [key for key in index if key.endswith("." + name)]
    if len(matches) != 1:
        raise ValueError(f"expected a unique parser declaration for {name}, got {matches}")
    return matches[0]


def render(rules, index, bounds):
    imports = {}
    blocks = []

    def symbol(key):
        module, name, _ = index[key]
        alias = imports.setdefault(module, f"source{len(imports)}")
        return f"{alias}.{name}"

    for name, (module, children) in rules.items():
        key = f"{module}.{name}"
        function = symbol(key)
        plan = native_choices.plan([symbol(resolve(index, module, child)) for child in children], prefix="")
        eq = "refl" if index[key][2] else f"(λ k src s p d. {symbol(key + '.eq_def')} src s p d k)"
        bound = bounds[name]
        guard = "" if bound is None else f"d ≤ {bound} → "
        limit = "" if bound is None else " limit"
        blocks.append(f"""
abbrev {name}-plan : Plan
{name}-plan = {plan}

abbrev pub {name} : Evidence
{name} xs old new i d r = {guard}Exact {function} xs old new i d r

pub {name}_model : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : NativeStep) →
    ({guard}{name}-plan.1 xs old new i d r) → {name} xs old new i d r
{name}_model xs old new i d r h{limit} =
    prove {function} {name}-plan {eq} xs old new i d r (h{limit})
""")
    header = """from Prim.Native.Nat use ℕ, ◌≤◌
use Rattle.seedbed_python.types as rt
from Rattle.seedbed_python.specs.Actions use NativeStep
from Rattle.seedbed_python.specs.ChildNode use Exact
from Rattle.seedbed_python.specs.Ordered use Evidence, Plan, leaf, alt, depth, prove
from RattleGenerated.Prelude use List
from std.Path use refl
"""
    return header + "".join(f"use ml.{m} as {a}\n" for m, a in imports.items()) + "".join(blocks)


def evidence(children, bounds, choice):
    def call(child, suffix=""):
        if child not in bounds:
            return "(absurd (grind default_tactic))"
        if bounds[child] is None:
            return f"known.{child}{suffix}.ensures.model"
        return f"(known.{child}{suffix}.ensures.ordered (grind default_tactic))"

    def step(child, tail):
        return choice(child, tail, call(child, "-found"))

    branches = native_choices.ordered(children, step, call(children[-1]))
    return native_choices.descending(branches)


MEMO = {
    "expression": ("star_expression", "expression", "disjunction", "bitwise_or", "primary"),
    "target": ("star_target", "target_with_star_atom", "t_primary", "del_target"),
    "string": ("strings",),
    "pattern": ("closed_pattern",),
}


def memo_bodies(target):
    calls = {}
    for module, names in MEMO.items():
        file = f"parser/{module}"
        source = port_runtime.erase(file, (target / f"src/{file}.rt").read_text())
        for tag in names:
            name = f"parse_{tag}"
            op = "left_recursive" if tag in {"primary", "t_primary"} else "memoized"
            native = tag.title().replace("_", "")
            native_choices.check_body(source, name, [op], extra=f", Memoized::{native}")
            calls[name] = module, op
    return calls


def memo_specs(calls, index):
    imports = {}
    blocks = []

    def symbol(key):
        module, name, _ = index[key]
        alias = imports.setdefault(module, f"source{len(imports)}")
        return f"{alias}.{name}"

    for name, (module, op) in calls.items():
        key = f"{module}.{name}"
        function = symbol(key)
        eq = "refl" if index[key][2] else f"(λ k src s p d. {symbol(key + '.eq_def')} src s p d k)"
        tag = f"model.Memoized-{name.removeprefix('parse_')}-con"
        blocks.append(f"""
abbrev pub {name} : Evidence
{name} xs old new i d r = Ready old i d {tag} → Exact {function} xs old new i d r

pub {name}_model : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : NativeStep) →
    Depth old new i d r (λ n. Complete {op} xs old new i n (project.parser-Memoized {tag}) r) →
    {name} xs old new i d r
{name}_model = caller {function} {op} {tag} {eq}
""")
    header = """from Prim.Native.Nat use ℕ
use ml.SeedbedPython.Types as model
from ml.SeedbedPython.FunsPart024 use memoized, left_recursive
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Actions use NativeStep
from Rattle.seedbed_python.specs.ChildNode use Exact, Depth
from Rattle.seedbed_python.specs.ColdMemo use Complete, Ready, caller
from Rattle.seedbed_python.specs.Ordered use Evidence
from RattleGenerated.Prelude use List
from std.Path use refl
"""
    return header + "".join(f"use ml.{m} as {a}\n" for m, a in imports.items()) + "".join(blocks)


def memo_calls(target, draft, paths, signature, depth):
    calls = memo_bodies(target)
    index = declarations(draft, {name: (module, []) for name, (module, _) in calls.items()})
    (target / "specs/MemoCalls.antt").write_text(memo_specs(calls, index))
    for name, (module, op) in calls.items():
        paths(target, f"parser/{module}", name, signature(name), "MemoCalls", name, name + "_model",
              ("-in_err-budget",), ARGUMENTS, recursive=True, evidence=depth(op), label="lookup")


def attach(target, draft, paths, signature, choice):
    rules = bodies(target)
    bounds = limits(rules)
    index = declarations(draft, rules)
    (target / "specs/WrapperCalls.antt").write_text(render(rules, index, bounds))
    for name, (module, children) in rules.items():
        facts = evidence(children, bounds, choice)
        bounded = bounds[name] is not None
        if bounded:
            facts = {k: f"(λ limit. {term})" for k, term in facts.items()}
        paths(target, f"parser/{module}", name, signature(name), "WrapperCalls", name, name + "_model",
              tuple(k for k in facts if k), ARGUMENTS, recursive=True, evidence=facts,
              label="ordered" if bounded else "model")
