import link_rattle as link
import native_choices
import native_wrappers
import port_runtime

RULE = "parse_compare_op_bitwise_or_pair"
FILE = "parser/expression"
HEADER = """from Prim.Native.Nat use ℕ
use ml.SeedbedPython.Types as model
from ml.SeedbedPython.FunsPart023 use parse-compare-op-bitwise_or_pair as dispatch
from ml.Proofs.Parser.PairCompare use parse-compare-op-bitwise_or_pair-eq as equation
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Comparison use Step, Compare, Enabled, pair_code, view
from Rattle.seedbed_python.specs.Guarded use Claim, Plan, Domain, depth, alt, leaf, prove
from RattleGenerated.Prelude use List
from std.Path use refl, ◌∙◌
"""

ALLOWED = """
abbrev allowed : model.Compare → Domain
allowed w xs old i d = Enabled xs old i d (project.parser-expression-Compare w)
"""


def names(source, tags):
    children = [f"parse_{name.lower()}_bitwise_or" for name in tags]
    native_choices.check_body(source, RULE, children)
    return dict(zip(children, tags.values(), strict=True))


def specs(children, index):
    blocks = []
    imports = {}

    def symbol(key):
        module, name, _ = index[f"expression.{key}"]
        alias = imports.setdefault(module, f"source{len(imports)}")
        return f"{alias}.{name}"

    plan = ""
    for child, tag in reversed(children.items()):
        op = symbol(child)
        eq = symbol(child + ".eq_def")
        arg = f"model.{tag}"
        head = f"pair_code view {op} (allowed {arg})"
        plan = f"alt {head} ({plan})" if plan else f"leaf {head}"
        blocks.append(f"""
abbrev pub {child} : List ℕ → rt.parser-Parser → rt.parser-Parser → ℕ → ℕ → Step → Type 0
{child} = Claim {head}

pub {child}_model : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : Step) →
    Compare xs old new i d (project.parser-expression-Compare {arg}) r → {child} xs old new i d r
{child}_model xs old new i d r h ready src s p b bytes same pos budget =
    let a = h ready {arg} refl src s p b bytes same pos budget in
    (a.0, {eq} src s p b ∙ a.1, a.2)
""")
    package = "".join(f"use ml.{m} as {a}\n" for m, a in imports.items())
    return HEADER + package + ALLOWED + "".join(blocks) + f"""
abbrev sequence : Plan pair_code view
sequence = depth pair_code view ({plan})

abbrev pub PairNeed : Domain
PairNeed = sequence.1

abbrev pub CompareOp : List ℕ → rt.parser-Parser → rt.parser-Parser → ℕ → ℕ → Step → Type 0
CompareOp = Claim pair_code view dispatch sequence.1

pub compare_op_model : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : Step) →
    sequence.2 xs old new i d r → CompareOp xs old new i d r
compare_op_model = prove pair_code view dispatch sequence equation
"""


def attach(target, draft, tags, paths, signature, choice):
    source = port_runtime.erase(FILE, (target / f"src/{FILE}.rt").read_text())
    children = names(source, tags)
    index = native_wrappers.declarations(draft, {RULE: ("expression", list(children))})
    (target / "specs/ComparisonCalls.antt").write_text(specs(children, index))

    def pair(name):
        return signature(name).replace("Step<NodeId>", "Step<(CmpOperator, NodeId)>")

    for child in children:
        paths(target, FILE, child, pair(child), "ComparisonCalls", child, child + "_model",
              (), native_wrappers.ARGUMENTS, recursive=True, evidence="known.compare_pair.ensures.model")
    facts = native_choices.evidence(list(children), choice)
    paths(target, FILE, RULE, pair(RULE), "ComparisonCalls", "CompareOp", "compare_op_model",
          tuple(k for k in facts if k), native_wrappers.ARGUMENTS, recursive=True, evidence=facts)


def repeat_pairs(target, paths):
    prefix = "parser-expression-repeat_compare_pair"
    module = "Rattle.seedbed_python.specs.ComparisonLoop"
    args = ("source.now", "state.old", "budget", "pairs")
    initial = " ".join(f"now.args.{arg}" for arg in args)
    inv = target / "proofs/Invariants.antt"
    old = f"""{prefix} = record {{
  loop-found = λ now. Preserves now.args.state.old now.state.old;"""
    new = old[:-1] + f" ×\n      TrackPairs {initial} now.state.old now.pairs;"
    inv.write_text(f"from {module} use Track as TrackPairs\n" + link.replace_once(inv.read_text(), old, new))
    signature = """fn repeat_compare_pair(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    pairs: Comparisons,
) -> Result<Comparisons, ParseError>"""
    call = """known.loop-found.state
    (record { ops = known.loop-found.pairs-ops; comparators = known.loop-found.pairs-comparators;
        end = known.loop-found.pairs-end })
    known.borrow-parse_compare_op_bitwise_or_pair.new known.parse_compare_op_bitwise_or_pair-found.result
    known.loop-found.invariant.1 known.parse_compare_op_bitwise_or_pair-found.ensures.model"""
    paths(target, FILE, "repeat_compare_pair", signature, "ComparisonLoop", "Repeat", "end_pairs",
          ("-in_err-found",), (*args, "state.new"), recursive=True, evidence={
              "-in_err-found": f"""{call}
    (inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state))""",
              "": f"""{call}
    (inr (elim known.after-match-found-2.branch [
      | inl way ↦ inr (way.in-Some.field-0, grind default_tactic, inl (grind default_tactic))
      | inr way ↦ inl (grind default_tactic)
    ]))""",
          })
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use begin_pairs, keep_pairs\n{needs}")
    inputs = " ".join(f"known.args.{x}" for x in args)
    for ending, proof in (
        ("init", f"begin_pairs {inputs}"),
        ("preserved", f"""keep_pairs {inputs} {call}
    known.in-Some.field-0 (record {{ ops = known.borrow-push.new; comparators = known.borrow-push-then-end-end.new;
        end = known.in-Some.field-0.end }}) (grind default_tactic) known.if-end-end.is
    (grind default_tactic, grind default_tactic, refl,
        grind only (known.ranges-loop-found.pairs-ops-facts.0, known.wide_words.address_space),
        grind only (known.ranges-loop-found.pairs-comparators-facts.0, known.wide_words.address_space))"""),
    ):
        goal = f"{prefix}-loop-found-{ending}"
        frame = ("grind default_tactic" if ending == "init" else
                 "grind only (known.loop-found.invariant.0, known.parse_compare_op_bitwise_or_pair-found.ensures.frame)")
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = ({frame}, {proof})
"""
    lib.write_text(text)


def compare_tail(target, paths):
    signature = """fn compare_tail(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    left: super::Hit<NodeId>,
) -> Step<NodeId>"""
    args = ("source.now", "state.old", "state.new", "pos", "budget", "left")
    witnesses = (f"borrow-{RULE}.new", f"{RULE}.result", f"{RULE}.ensures.model")
    some = f"known.in-Some.field-0, grind only (known.in_ok-{RULE}.is, known.in-Some.is)"
    kept = "refl, known.end-state"
    advance = f"inr (inr ({some}, grind only known.if-end-end.is,"
    cases = {
        f"-in_err-{RULE}": f"(inl (known.in_err-{RULE}.field-0, known.in_err-{RULE}.is, {kept}))",
        f"-else-{RULE}": f"(inr (inl (inl (grind only (known.in_ok-{RULE}.is, known.in-None.is)), ({kept}))))",
        "-then-end-end": f"(inr (inl (inr ({some}, known.if-end-end.is), ({kept}))))",
        "-then-can_skip_comparison": f"""({advance}
        inl (grind only (known.can_skip_comparison.ensures.model, known.if-can_skip_comparison.is),
             known.finish_compare.ensures.model))))""",
    }
    finish = """(inr (grind only known.if-end-end-2.is,
            grind only (known.deref.ensures.value, known.deref-2.ensures.value, known.finish_compare-2.ensures.model)))"""
    for branch, variant, proof in (("-in_err-pairs", "err", f"({kept})"),
                                   ("-then-end-end-2", "ok", f"(inl (known.if-end-end-2.is, ({kept})))"),
                                   ("", "ok", finish)):
        result = f"known.in_{variant}-pairs"
        cases[branch] = f"""({advance}
        inr (known.borrow-repeat_compare_pair.new, {variant.title()} {result}.field-0,
            grind only (known.new.ensures.value, known.new-2.ensures.value, known.push.ensures.value,
                known.push-2.ensures.value, {result}.is, known.repeat_compare_pair-pairs.ensures.model),
            {proof}))))"""
    paths(target, FILE, "compare_tail", signature, "ComparisonTail", "Tail", "collect_tail",
          tuple(k for k in cases if k), args, recursive=True, witnesses=witnesses, evidence=cases)
