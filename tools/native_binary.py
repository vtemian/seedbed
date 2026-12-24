import link_rattle as link
import native_choices
import native_rules

FILE = "parser/expression"
MODULE = "BinaryLevels"
ARGS = ("source.now", "state.old", "state.new", "pos", "budget")
LEVELS = (
    ("Term", "term", "parse_term", "parse-term", "parse-term-eq"),
    ("Sum", "sum", "parse_sum", "parse-sum", "parse-sum-eq"),
    ("ShiftExpr", "shift", "parse_shift_expr", "parse-shift-expr", "parse-shift-expr-eq"),
    ("BitwiseAnd", "band", "parse_bitwise_and", "parse-bitwise_and", "parse-bitwise_and_eq"),
    ("BitwiseXor", "bxor", "parse_bitwise_xor", "parse-bitwise-xor", "parse-bitwise-xor-eq"),
    ("BitwiseOr", "bor", "bitwise_or_raw", "bitwise_or_raw", "bitwise_or_raw-eq"),
)

HEADER = """from Prim.Native.Nat use ℕ, ◌<◌
from ml.SeedbedPython.Types use BinaryLevel, BinaryLevel-term-con as term, BinaryLevel-sum-con as sum,
    BinaryLevel-shift_expr-con as shift, BinaryLevel-bitwise_and-con as band,
    BinaryLevel-bitwise_xor-con as bxor, BinaryLevel-bitwise_or-con as bor
use ml.Proofs.Parser.FastBinary as binary
use ml.SeedbedPython.FunsPart024 as impl
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Actions use NativeStep
from Rattle.seedbed_python.specs.Arena use word_code
from Rattle.seedbed_python.specs.BinaryOperator use Exact as Inspect
from Rattle.seedbed_python.specs.BinaryStart use plan, More
from Rattle.seedbed_python.specs.BinaryStep use Continue
from Rattle.seedbed_python.specs.ChildNode use Exact, Hit
from Rattle.seedbed_python.specs.Guarded use Plan, Domain, Claim, depth, prove
from Rattle.seedbed_python.specs.Ordered use Evidence
from Rattle.seedbed_python.specs.UnaryPlans use roll, signs
from Rattle.seedbed_python.specs.Wildcard use Miss
from RattleGenerated.Prelude use Ok, Option, Some, None, List, inl, inr, ◌⊎◌
from std.Path use subst, sym, refl, ◌≡◌

abbrev Parser : Type 0
Parser = rt.parser-Parser

abbrev Tag : Type 0
Tag = rt.parser-expression-BinaryLevel

abbrev pub select : Tag → BinaryLevel
select rt.parser-expression-BinaryLevel.Term = term
select rt.parser-expression-BinaryLevel.Sum = sum
select rt.parser-expression-BinaryLevel.ShiftExpr = shift
select rt.parser-expression-BinaryLevel.BitwiseAnd = band
select rt.parser-expression-BinaryLevel.BitwiseXor = bxor
select rt.parser-expression-BinaryLevel.BitwiseOr = bor

abbrev layer : BinaryLevel → Domain → Plan word_code project.tree-NodeId
layer w P = depth word_code project.tree-NodeId (plan w P)

"""

LOOP = """
abbrev pub Right : List ℕ → Parser → Parser → ℕ → ℕ → Tag → NativeStep → Type 0
Right xs old new i d k r = (f : ℕ) → input (select k) f xs old i d →
    Exact (binary.operand (select k)) xs old new i d r

pub right_model : (xs : List ℕ) (old new : Parser) (i d : ℕ) (k : Tag) (r : NativeStep) →
    ((t : Tag) × (v : NativeStep) × (k ≡ t) × (r ≡ v) × Right xs old new i d t v) → Right xs old new i d k r
right_model xs old new i d k r h = coe 1 0 (j. Right xs old new i d (h.2 j) (h.3 j)) h.4

mod _ (xs : List ℕ) (old : Parser) (start : ℕ × Option Hit) (d : ℕ) (k : Tag) where
  abbrev pub Rest : Parser → NativeStep → Type 0
  Rest new r = (f : ℕ) → More (select k) (input (select k) f) xs start.0 d new r old start.1

  abbrev pub Track : Parser → Hit → Type 0
  Track mid left = (new : Parser) (r : NativeStep) (f : ℕ) →
      Continue (select k) (input (select k) f) xs start.0 d new r mid left →
      More (select k) (input (select k) f) xs start.0 d new r old start.1

  pub begin_binary : (z : Hit) → start.1 ≡ Some z → start.0 < z.end → Track old z
  begin_binary z first moved new r f live =
      subst (More (select k) (input (select k) f) xs start.0 d new r old) (sym first) (inr (moved, live))

  pub miss_binary : (new : Parser) (r : NativeStep) → Miss old new r →
      (start.1 ≡ None) ⊎ ((z : Hit) × (start.1 ≡ Some z) × ¬ (start.0 < z.end)) → Rest new r
  miss_binary new r h stop f =
      let Q = More (select k) (input (select k) f) xs start.0 d new r old in
      elim stop [
        | inl empty ↦ subst Q (sym empty) h
        | inr short ↦ subst Q (sym short.1) (inl (grind only short.2, h))
      ]

pub entered : (v : NativeStep) (Q : Option Hit → Type 0) (first : Option Hit) →
    v ≡ Ok first → Q first → ((v ≡ Ok None) × Q None) ⊎ ((z : Hit) × (v ≡ Ok (Some z)) × Q (Some z))
entered v Q None eq h = inl (eq, h)
entered v Q (Some z) eq h = inr (z, eq, h)

pub inspect_binary : (mid : Parser) (i : ℕ) (k : Tag) (v x : Option rt.tree-Operator) →
    Inspect mid i k v → v ≡ x → Inspect mid i (project.parser-expression-BinaryLevel (select k)) x
inspect_binary mid i k v x seen eq =
    let same = canonical k in
    coe 0 1 (j. Inspect mid i (same j) (eq j)) seen
"""


def generate():
    blocks = []
    inputs = []
    names = []
    previous = "roll signs f"
    for tag, w, name, op, eq in LEVELS:
        builder = "plan" if w == "bor" else "layer"
        stage = f"{w}_plan"
        blocks.append(f"""
abbrev {stage} : ℕ → Plan word_code project.tree-NodeId
{stage} f = {builder} {w} ({previous})

abbrev pub {name}_after : ℕ → List ℕ → ℕ → ℕ → Parser → NativeStep → Parser → Option Hit → Type 0
{name}_after f = More {w} ({previous})

abbrev pub {name} : Evidence
{name} xs old new i d r = (f : ℕ) → Claim word_code project.tree-NodeId impl.{op} ({stage} f).1 xs old new i d r

pub {name}_model : (xs : List ℕ) (old new : Parser) (i d : ℕ) (r : NativeStep) →
    ((f : ℕ) → ({stage} f).2 xs old new i d r) → {name} xs old new i d r
{name}_model xs old new i d r h f =
    prove word_code project.tree-NodeId impl.{op} ({stage} f) binary.{eq} xs old new i d r (h f)
""")
        inputs.append(f"input {w} f = {previous}\n")
        names.append(f"canonical rt.parser-expression-BinaryLevel.{tag} = refl\n")
        previous = f"({stage} f).1"
    return (HEADER + "".join(blocks) + "\nabbrev pub input : BinaryLevel → ℕ → Domain\n" + "".join(inputs)
            + "\ncanonical : (k : Tag) → k ≡ project.parser-expression-BinaryLevel (select k)\n" + "".join(names) + LOOP)


def attach(target, paths, ensure, signature):
    (target / "specs/BinaryLevels.antt").write_text(generate())
    lib = target / "proofs/Lib.antt"
    lib.write_text("use Rattle.seedbed_python.specs.BinaryLevels as binary_levels\n" + lib.read_text())
    child = "parse_factor"
    clause = "prefix"
    cases = []
    for tag, w, name, _, _ in LEVELS:
        call = f"known.{child}-first.ensures.{clause} f"
        cases.append(f"(_, _, way.in-{tag}.is, way.value-is, way.{child}.ensures.{clause})")
        head = f"(known.borrow-{child}.new, known.{child}-first.result, {call}, "
        depth = "known.args.budget" if w == "bor" else "known.in_ok-budget.field-0"
        after = f"""(binary_levels.{name}_after f known.args.source.now known.args.pos {depth}
            known.args.state.new known.binary_more.result known.borrow-{child}.new)"""
        facts = {
            "-in_err-first": head + "inl (known.in_err-first.field-0, grind default_tactic, refl, grind default_tactic))",
            "": head + f"inr (binary_levels.entered known.{child}-first.result {after} known.in_ok-first.field-0 "
                       "known.in_ok-first.is (known.binary_more.ensures.binary f)))",
        }
        if w != "bor":
            facts = native_choices.descending(facts)
        paths(target, FILE, name, signature(name), MODULE, name, name + "_model",
              tuple(k for k in facts if k), ARGS, recursive=True, label="binary",
              evidence={k: f"(λ f. {v})" for k, v in facts.items()})
        child, clause = name, "binary"

    def binary(name):
        return signature(name).removeprefix("pub(super) ").replace(") ->", "    level: BinaryLevel,\n) ->")

    paths(target, FILE, "binary_right", binary("binary_right"), MODULE, "Right", "right_model", (),
          (*ARGS, "level"), recursive=True, label="binary", evidence=native_rules.branches(cases[::-1], "level"))
    more = binary("binary_more").replace("pos: usize", "start: (usize, Option<super::Hit<NodeId>>)")
    args = ("source.now", "state.old", "start", "budget", "level")
    ensure(target, FILE, more, MODULE, "Rest", (*args, "state.new"), recursive=True, label="binary")
    loop(target, " ".join(f"known.args.{x}" for x in args))


def loop(target, args):
    inv = target / "proofs/Invariants.antt"
    old = """parser-expression-binary_more = record {
  loop-state = λ now. Preserves now.args.state.old now.state.old;"""
    new = old[:-1] + """ ×
      BinaryTrack now.args.source.now now.args.state.old now.args.start now.args.budget now.args.level
          now.state.old now.left;"""
    inv.write_text("from Rattle.seedbed_python.specs.BinaryLevels use Track as BinaryTrack\n"
                   + link.replace_once(inv.read_text(), old, new))
    state = "known.loop-state.state known.loop-state.left"
    track = "known.loop-state.invariant.1"
    level = "(select_level known.args.level)"
    inspect = f"""(inspect_binary known.loop-state.state known.loop-state.left.end known.args.level
        known.next_operator-op.result _ known.next_operator-op.ensures.model (grind default_tactic))"""
    step = f"""advance_binary {level} (binary_input {level} f) known.args.source.now
      known.args.start.0 known.args.budget new r {state}
      known.in-Some-next_operator.field-0 known.borrow-binary_right.new known.binary_right.result
      {inspect} (grind default_tactic) (known.binary_right.ensures.binary f)"""
    done = f"""binary_iteration {level} known.args.source.now known.args.start.0 known.args.budget
      known.args.state.new _ {state} None {inspect} (refl, known.end-state)"""
    built = """inr (inr (known.in-Some-binary_right.field-0, grind default_tactic,
        (known.borrow-finish.new, known.finish.result, known.finish.ensures.model, """
    kept = built + "inr (inr (known.in-Some-finish.field-0, grind default_tactic, live)))))"
    errors = "inl (known.in_err-{}.field-0, grind default_tactic, refl, known.end-state)"
    endings = {
        "in_err-binary_right": errors.format("binary_right"),
        "else-binary_right": "inr (inl (grind default_tactic, (refl, known.end-state)))",
        "in_err-finish": built + errors.format("finish") + ")))",
        "else-finish": built + "inr (inl (grind default_tactic, (grind default_tactic, known.end-state))))))",
    }
    miss = f"miss_binary {args} known.args.state.new _ (grind default_tactic) "
    proofs = {
        "loop-state-init": f"""(grind default_tactic, begin_binary {args}
        known.in-Some.field-0 known.in-Some.is (grind default_tactic))""",
        "loop-state-preserved": f"""(grind default_tactic, λ new r f live.
    {track} new r f ({step} ({kept})))""",
        "else-first": miss + "(inl known.in-None.is)",
        "then-end-pos": miss + "(inr (known.in-Some.field-0, known.in-Some.is, grind default_tactic))",
        "else-next_operator": f"λ f. {track} known.args.state.new _ f (λ _. {done})",
    }
    for key, outcome in endings.items():
        last = step.replace("budget new r ", "budget known.args.state.new _ ")
        proofs[key] = f"λ f. {track} known.args.state.new _ f ({last} ({outcome}))"
    lib = target / "proofs/Lib.antt"
    marker = "from Rattle.seedbed_python.crate.needs use\n"
    imports = """from Rattle.seedbed_python.specs.BinaryStep use iteration as binary_iteration, advance_binary
from Rattle.seedbed_python.specs.BinaryLevels use begin_binary, miss_binary, inspect_binary,
    select as select_level, input as binary_input
"""
    text = link.replace_once(lib.read_text(), marker, imports + marker)
    for key, proof in proofs.items():
        suffix = key if key.startswith("loop-") else f"returns-{key}-clause-binary"
        goal = f"parser-expression-binary_more-{suffix}"
        text = link.replace_once(text, marker, f"{marker}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)
