import native_choices
import native_wrappers
import port_runtime

RULE = "parse_compare_op_bitwise_or_pair"
FILE = "parser/expression"
HEADER = """from Prim.Native.Nat use ℕ
use ml.SeedbedPython.Types as model
from ml.SeedbedPython.FunsPart024 use parse-compare-op-bitwise_or_pair as dispatch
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
