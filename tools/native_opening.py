import native_choices
from native_wrappers import ARGUMENTS

GROUP = ("-else-found",)
ELTS = ("-in_err-elts",)
COMP = (*GROUP, "-in_err-found-2", "-else-found-2", "-in_err-generators")
OPENERS = {
    "tuple": ("TupleRule", "lpar", ELTS),
    "group": ("Group", "lpar", GROUP),
    "genexp": ("CompGenexp", "lpar", COMP),
    "list": ("ListRule", "lsqb", ELTS),
    "listcomp": ("CompBracket", "lsqb", COMP),
    "dict": ("KvDictRule", "lbrace", ("-in_err-keys", "-in_err-values")),
    "set": ("ListCallee", "lbrace", GROUP + ELTS),
    "dictcomp": ("CompDict", "lbrace", (*COMP, "-else-value")),
    "setcomp": ("CompBracket", "lbrace", COMP),
    "group_pattern": ("PatGroup", "lpar", GROUP),
}


def render():
    header = """from Prim.Native.Nat use ℕ
use ml.SeedbedPython.Types as model
use ml.SeedbedPython.FunsPart023 as impl
use Rattle.seedbed_python.types as rt
from Rattle.seedbed_python.specs.Actions use state_code, step_code, NativeStep
from Rattle.seedbed_python.specs.ChildNode use Depth
from Rattle.seedbed_python.specs.KeywordRules use miss
from Rattle.seedbed_python.specs.Opening use Opening, outside
from Rattle.seedbed_python.specs.Ordered use Evidence
from Rattle.seedbed_python.specs.ParserInput use Has
from Rattle.seedbed_python.specs.TokenChoice use rejected
from Rattle.seedbed_python.specs.Wildcard use Miss
from RattleGenerated.Prelude use List
use Rattle.seedbed_python.specs.Projection as project
"""
    blocks = []
    modules = {}
    for rule, (module, token, _) in OPENERS.items():
        name = "parse_" + rule
        op = name.replace("_", "-")
        k = f"model.TokenKind-{token}-con"
        alias = modules.setdefault(module, f"source{len(modules)}")
        blocks.append(f"""
abbrev pub {name} : Evidence
{name} = Opening impl.{op} {k}

pub open_{name} : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : NativeStep) →
    Depth old new i d r (λ n. (¬ Has old.tokens i (project.token-TokenKind {k})) → Miss old new r) →
    {name} xs old new i d r
open_{name} = outside impl.{op} {k} _ {alias}.{op}-eq
    (λ src s p d away. rejected (state_code step_code) s p {k} _ (miss s) away)
""")
    return header + "".join(f"use ml.Proofs.Parser.{m} as {a}\n" for m, a in modules.items()) + "".join(blocks)


def evidence(extra):
    entered = "(λ away. absurd (away (grind only (known.at.ensures.value, known.if-not-at.is))))"
    cases = dict.fromkeys(("", "-in_err-found", "-then-not-at-2", *extra), entered)
    cases["-then-not-at"] = "(λ _. grind default_tactic)"
    return native_choices.descending(cases)


def attach(target, paths, signature):
    (target / "specs/OpenRules.antt").write_text(render())
    for rule, (_, _, extra) in OPENERS.items():
        module = "pattern" if rule == "group_pattern" else "expression"
        name = "parse_" + rule
        facts = evidence(extra)
        paths(target, f"parser/{module}", name, signature(name), "OpenRules", name, "open_" + name,
              tuple(k for k in facts if k), ARGUMENTS, recursive=True, evidence=facts, label="opening")
