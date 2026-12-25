from textwrap import indent

import native_atoms
import native_choices
import native_edges
from native_wrappers import ARGUMENTS

RULES = (
    ("expression", "parse_tuple", "parse-tuple", "tuple_items", "late.tuple-items", "front.tuple", "par", "Tuple", "Load"),
    ("expression", "parse_list", "parse-list", "parse_star_named_expressions", "early.parse-star-named-expressions",
     "(plan named true)", "sqb", "List", "Load"),
    ("expression", "parse_set", "parse-set", "parse_star_named_expressions", "early.parse-star-named-expressions",
     "(plan named true)", "brace", "Set", ""),
    ("pattern", "bracket_sequence", "bracket_sequence", "parse_maybe_sequence_pattern", "late.parse_maybe_sequence_pattern",
     "(plan (maybe_at C) true)", "sqb", "MatchSequence", ""),
    ("pattern", "parenthesized_sequence", "parenthesized_sequence", "parse_open_sequence_pattern",
     "early.parse-open_sequence_pattern", "(front.pattern_at C)", "par", "MatchSequence", ""),
    ("target", "del_tuple", "del_tuple", "parse_del_targets", "late.parse_del_targets", "(plan (using deleting F) true)", "par", "Tuple", "Del"),
    ("target", "del_list", "del_list", "parse_del_targets", "late.parse_del_targets", "(plan (using deleting F) true)", "sqb", "List", "Del"),
    ("target", "list_target", "list-target", "parse_star_targets_list_seq", "late.parse-star_targets_list-seq",
     "(plan (using target F) true)", "sqb", "List", "Store"),
    ("target", "tuple_target", "tuple-target", "parse_star_targets_tuple_seq", "late.parse-star_targets_tuple-seq",
     "(tuple_sequence (using target F))", "par", "Tuple", "Store"),
)


def kind(node, context):
    if node == "MatchSequence":
        return """(λ x. model.NodeKind-Pattern-con (model.Pattern-match_sequence-con x),
     λ x. rt.tree-NodeKind.Pattern (rt.tree-Pattern.MatchSequence x), λ x. refl)"""
    name = "tuple" if node == "Tuple" else node
    ctx = f" model.ExprContext-{context.lower()}-con" if context else ""
    view = f" rt.tree-ExprContext.{context}" if context else ""
    return f"""(λ x. model.NodeKind-Expr-con (model.Expr-{name}-con x{ctx}),
     λ x. rt.tree-NodeKind.Expr (rt.tree-Expr.{node} x{view}), λ x. refl)"""


def render():
    text = """from Prim.Native.Nat use ℕ
from ml.Base.Data use true, false
use ml.SeedbedPython.Types as model
use ml.SeedbedPython.FunsPart021 as early
use ml.SeedbedPython.FunsPart023 as late
use ml.Proofs.Parser.TotalB as expr
use ml.Proofs.Parser.LiteralPatternTotal as pattern
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
use Rattle.seedbed_python.specs.SequenceFront as front
from Rattle.seedbed_python.specs.Actions use NativeStep
from Rattle.seedbed_python.specs.Arena use word_code
from Rattle.seedbed_python.specs.CommaLists use plan, tuple_sequence, named
from Rattle.seedbed_python.specs.CommaLoop use maybe_at, deleting, target, using
from Rattle.seedbed_python.specs.Display use display
from Rattle.seedbed_python.specs.Guarded use Plan, Domain, depth, Claim, prove
from Rattle.seedbed_python.specs.Ordered use Evidence
from RattleGenerated.Prelude use List
from std.Path use refl
"""
    targets = """from Prim.Native.Nat use ℕ
use ml.SeedbedPython.FunsPart023 as late
use ml.Proofs.Parser.TargetTotal as deletion
use ml.Proofs.Parser.StarTargetTotal as star
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
use Rattle.seedbed_python.specs.DisplayRules as rules
from Rattle.seedbed_python.specs.Actions use NativeStep
from Rattle.seedbed_python.specs.Arena use word_code
from Rattle.seedbed_python.specs.Guarded use Plan
from Rattle.seedbed_python.specs.Ordered use Evidence
from Rattle.seedbed_python.specs.SliceChoice use Indexed, Paths, via
from Rattle.seedbed_python.specs.TargetFinal use inputs, starred
from RattleGenerated.Prelude use List
"""
    for module, name, op, _, child, domain, delim, node, ctx in RULES:
        call = f"""display
    {kind(node, ctx)}
    model.TokenKind-r{delim}-con {str(node != 'Set').lower()} model.TokenKind-l{delim}-con {child} {domain}.1"""
        if module == "target":
            text += f"""
abbrev pub {name}_plan : Domain → Plan word_code project.tree-NodeId
{name}_plan F = {call}
"""
            family, eq = ("(starred n)", "star") if ctx == "Store" else ("(inputs n).1", "deletion")
            targets += f"""
abbrev {name}_plan : ℕ → Plan word_code project.tree-NodeId
{name}_plan n = rules.{name}_plan {family}

abbrev pub {name} : Evidence
{name} = Indexed late.{op} {name}_plan

pub display_{name} : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : NativeStep) →
    Paths late.{op} {name}_plan xs old new i d r → {name} xs old new i d r
display_{name} = via late.{op} {name}_plan (λ n j src s p d. {eq}.{op}-eq_def src s p d j)
"""
            continue
        eq = {"expression": "expr", "pattern": "pattern"}[module]
        if module == "expression":
            call = f"depth word_code project.tree-NodeId ({call})"
        block = f"""
abbrev pub {name}_plan : Plan word_code project.tree-NodeId
{name}_plan = {call}

abbrev pub {name} : Evidence
{name} = Claim word_code project.tree-NodeId late.{op} {name}_plan.1

pub display_{name} : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : NativeStep) →
    {name}_plan.2 xs old new i d r → {name} xs old new i d r
display_{name} = prove word_code project.tree-NodeId late.{op} {name}_plan
    (λ j src s p d. {eq}.{op}-eq_def src s p d j)
"""
        if module == "pattern":
            block = "\nmod _ (C : Domain) where" + indent(block, "  ")
        text += block
    return text, targets


def evidence(module, child, node):
    field = "patterns" if module == "pattern" else "elts"
    tails = {"-then-not-at-2": "inr (grind default_tactic)"}
    for path, tag, status, finish in (
        ("-in_err-" + field, "Err", "in_err", "(refl, known.end-state)"),
        ("", "Ok", "in_ok", "known.finish.ensures.model"),
    ):
        branch = f"known.{status}-{field}"
        tails[path] = f"""inl (grind default_tactic, (known.borrow-add_list.new, {tag} {branch}.field-0,
              grind only (known.deref.ensures.value, {branch}.is, known.add_list-{field}.ensures.model), {finish}))"""
    calls = {"-in_err-found": "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)"}
    if node == "Set":
        calls["-else-found"] = "inr (None, grind default_tactic, (grind default_tactic))"
    for path, end in tails.items():
        if node == "Set":
            calls[path] = f"inr (Some known.in-Some.field-0, grind default_tactic, {end})"
        else:
            calls[path] = f"""inr (known.in_ok-found.field-0, known.in_ok-found.is,
            (known.match-found.value-field-0, known.match-found.value-field-1,
              elim known.match-found.branch [
                | inl way ↦ grind default_tactic
                | inr way ↦ grind default_tactic
              ], elim known.match-found.branch [
                | inl way ↦ grind default_tactic
                | inr way ↦ grind default_tactic
              ], {end}))"""
    index = {"target": " f", "pattern": " level"}.get(module, "")
    facts = {"-then-not-at": "(λ _. inr (grind default_tactic))"}
    for path, outcome in calls.items():
        facts[path] = f"""(λ ready. inl (grind default_tactic, (known.borrow-{child}.new, known.{child}-found.result,
          known.{child}-found.ensures.gather{index} (ready (grind default_tactic)), {outcome})))"""
    return native_choices.descending(facts) if module == "expression" else facts


def attach(target, paths, signature):
    rules, targets = render()
    (target / "specs/DisplayRules.antt").write_text(rules)
    (target / "specs/TargetDisplay.antt").write_text(targets)
    for module, name, _, child, _, _, _, node, _ in RULES:
        header = signature(name) if module == "expression" else native_atoms.signature(name)
        if name == "parenthesized_sequence":
            header = signature(name).removeprefix("pub(super) ")
        facts = evidence(module, child, node)
        model = "DisplayRules"
        if module == "target":
            model = "TargetDisplay"
            facts = {k: f"(λ f. {term})" for k, term in facts.items()}
        paths(target, f"parser/{module}", name, header, model, name, "display_" + name,
              tuple(k for k in facts if k), ARGUMENTS, recursive=True, evidence=facts, label="display",
              domain=native_edges.PATTERN_LEVEL if module == "pattern" else None)


def choices(target, paths, signature, choice):
    def attempt(child, fallback):
        if child in ("parse_dict", "parse_dictcomp"):
            label = "display" if child == "parse_dict" else "comprehension"
            invoke = f"(λ ready. known.{child}-found.ensures.{label} ready.0 ready.1)"
            return choice(child, fallback, invoke)
        label = "edge" if child == "parse_group" else "display"
        if module == "pattern":
            label += " level"
        return choice(child, fallback, f"known.{child}-found.ensures.{label}")

    for name, result, children in (
        ("atom_parenthesized", "Parens", ("parse_tuple", "parse_group", "parse_genexp")),
        ("atom_bracketed", "Brackets", ("parse_list", "parse_listcomp")),
        ("atom_braced", "Braces", ("parse_dict", "parse_set", "parse_dictcomp", "parse_setcomp")),
        ("parse_sequence_pattern", "Sequence", ("bracket_sequence", "parenthesized_sequence")),
    ):
        if result == "Sequence":
            module, header = "pattern", signature(name)
            order = native_choices.ordered(children, attempt, "known.parenthesized_sequence.ensures.display level")
            facts = native_choices.descending(order)
        else:
            module, header = "expression", native_atoms.signature(name)
            fallback = f"(λ ready. known.{children[-1]}.ensures.comprehension ready.0 ready.1)"
            order = native_choices.ordered(children, attempt, fallback)
            facts = {"-then-not-at": "(inr (grind default_tactic))"}
            for path, term in order.items():
                facts[path] = f"(inl (grind default_tactic, {term}))"
        paths(target, f"parser/{module}", name, header, "DisplayChoice", result, "choose_" + result.lower(),
              tuple(k for k in facts if k), ARGUMENTS, recursive=True, label="display", evidence=facts,
              domain=native_edges.PATTERN_LEVEL if module == "pattern" else None)
