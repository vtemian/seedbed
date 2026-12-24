import native_cases

PREDICATES = (
    ("pattern", "followed_by_pattern_stop", None, False, "Dot Lpar Equal"),
    ("statement", "ends_statements", 65, False, "Dedent EndOfFile"),
    ("expression", "can_try_primary", 16, True, "KwAwait KwNot Plus Minus Tilde"),
    ("expression", "ends_expression", None, False, "Comma Rpar Newline Rbrace Rsqb Colon"),
    ("expression", "closing_delimiter", 33, False, "Rpar Rsqb Rbrace"),
    ("expression", "can_skip_comparison", 2, True,
     "EqEqual NotEqual LessEqual Less GreaterEqual Greater KwNot KwIn KwIs"),
)

HEADER = """from Prim.Native.Nat use ℕ, ◌≤◌
from ml.Base.Data use Bool, Bool-coded, true
use ml.SeedbedPython.Types as model
use ml.SeedbedPython.FunsPart001 as impl
use ml.SeedbedPython.FunsPart022 as later
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Conditions use either, unless, absent, gated
from Rattle.seedbed_python.specs.Lookahead use Test, probe, settle
from Rattle.seedbed_python.specs.ParserInput use Has
from Rattle.seedbed_python.specs.Results use Returns
from Rattle.seedbed_python.specs.Storage use Count, count
from std.Logic use ◌↔◌, ◌⊎◌
from std.Path use subst, ◌≡◌
"""


def chain(kinds, labels, negative):
    relation = "×" if negative else "⊎"
    prefix = "¬ " if negative else ""
    facts = [f"({prefix}Has state.tokens pos rt.token-TokenKind.{k})" for k in kinds]
    probes = [f"(probe s p model.{labels[k]})" for k in kinds]
    predicate = facts[-1]
    proof = f"(absent {probes[-1]})" if negative else probes[-1]
    combine = "unless" if negative else "either"
    for fact, probe in zip(reversed(facts[:-1]), reversed(probes[:-1]), strict=True):
        predicate = f"({fact} {relation} {predicate})"
        proof = f"({combine} {probe} {proof})"
    return predicate, proof


def proof(name, op, minimum, predicate, tests):
    args = "state pos"
    native = "(state : rt.parser-Parser) (pos : ℕ)"
    model = "(s : model.Parser) (p : Count)"
    paths = "same index"
    invoke = f"{op} s p"
    inputs = "(same i) (index i)"
    extra = ""
    if minimum is not None:
        args += " budget"
        native += " (budget : ℕ)"
        model += " (d : Count)"
        paths += " depth"
        invoke += " d"
        inputs += " (depth i)"
        extra = "budget ≡ count d → "
        predicate = f"{minimum} ≤ budget × ({predicate})"
        tests = f"(gated {minimum} (count d) {tests})"
    return f"""abbrev holds-{name} : {native} → Type 0
holds-{name} {args} = {predicate}

unfoldable pub Model-{name} : {native} → Bool → Type 0
Model-{name} {args} b = {model} →
    state ≡ project.parser-Parser s → pos ≡ count p → {extra}Returns Bool-coded (λ a. a) ({invoke}) b

pub link-{name} : {native} (b : Bool) →
    ((b ≡ true) ↔ holds-{name} {args}) → Model-{name} {args} b
unfolding Model-{name}
link-{name} {args} b h s p {"d " if minimum is not None else ""}{paths} =
    settle {tests} b
        (subst (λ P. (b ≡ true) ↔ P) (λ i. holds-{name} {inputs}) h)
"""


SELECTORS = (
    ("lambda", "follows", "follow", "Follow"),
    ("parameter", "follows", "follow", "Follow"),
    ("statement", "starts_keyword_statement", "which", "KeywordStatement"),
)


def selector(module, name, op, label, types, labels):
    key = f"parser-{module}-{label}"
    (_, ty, choices), = (row for row in types[label] if row[0] == key)
    native = f"(state : rt.parser-Parser) (pos : ℕ) (which : rt.{key})"
    model = f"(s : model.Parser) (p : Count) (w : model.{ty})"
    facts = [f"abbrev pub holds-{name} : {native} → Type 0"]
    tests = [f"""pub check-{name} : {model} →
    Test ({op} s p w) (holds-{name} (project.parser-Parser s) (count p) (project.{key} w))"""]
    for variant, tag in choices.items():
        kinds = [variant]
        if label == "KeywordStatement":
            kinds = ["KwImport", "KwFrom"] if variant == "Import" else ["Kw" + variant]
        predicate, test = chain(kinds, labels, False)
        facts.append(f"holds-{name} state pos rt.{key}.{variant} = {predicate}")
        tests.append(f"check-{name} s p model.{tag} = {test}")
    return "\n".join(facts) + "\n\n" + "\n".join(tests) + f"""

unfoldable pub Model-{name} : {native} → Bool → Type 0
Model-{name} state pos which b = {model} →
    state ≡ project.parser-Parser s → pos ≡ count p → which ≡ project.{key} w →
    Returns Bool-coded (λ a. a) ({op} s p w) b

pub link-{name} : {native} (b : Bool) →
    ((b ≡ true) ↔ holds-{name} state pos which) → Model-{name} state pos which b
unfolding Model-{name}
link-{name} state pos which b h s p w same index kind =
    settle (check-{name} s p w) b
        (subst (λ P. (b ≡ true) ↔ P) (λ i. holds-{name} (same i) (index i) (kind i)) h)
"""


EXPRESSION_STARTS = (
    "Name", "KwTrue", "KwFalse", "KwNone", "String", "FstringStart", "TstringStart", "Number",
    "Lpar", "Lsqb", "Lbrace", "Ellipsis", "KwLambda", "KwNot", "KwAwait", "Plus", "Minus", "Tilde", "Star",
)


def expression_table(labels):
    missing = set(EXPRESSION_STARTS) - labels.keys()
    if missing:
        raise ValueError(f"unknown expression starts {sorted(missing)}")
    lines = ["""from ml.Aeneas.Std.Primitives use Aeneas-Std-bind as bind, bind_tc_ok
from ml.Base.Data use Bool, Bool-coded, true, false
from ml.Init.Prelude use Bool-beq, Bool-not
use ml.SeedbedPython.Types as model
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Lookahead use Run, done
from std.Path use ◌≡◌

abbrev pub blocked : rt.token-TokenKind → Bool"""]
    lines.extend(f"blocked rt.token-TokenKind.{name} = false" for name in EXPRESSION_STARTS)
    lines.append("""blocked _ = true

abbrev negate : Bool → Run
negate b = done (Bool-not (Bool-beq b true))

abbrev pub classify : model.Token → Run
classify t = bind ⦃cα = Bool-coded⦄ ⦃cβ = Bool-coded⦄ (elim t.kind as (λ _. Run) [""")
    for name, tag in labels.items():
        value = "true" if name in EXPRESSION_STARTS else "false"
        lines.append(f"    | model.{tag} ↦ done {value}")
    lines.append("""  ]) negate

pub decision : (k : model.TokenKind) (r : model.TextRange) →
    classify (record { kind = k; range = r }) ≡ done (blocked (project.token-TokenKind k))""")
    for name, tag in labels.items():
        value = "true" if name in EXPRESSION_STARTS else "false"
        lines.append(f"decision model.{tag} r = bind_tc_ok Bool Bool-coded Bool Bool-coded {value} negate")
    return "\n".join(lines) + "\n"


def expression(target, labels, paths):
    (target / "specs/ExpressionTable.antt").write_text(expression_table(labels))
    signature = "fn cannot_start_expression(state: &Parser, pos: usize, budget: usize) -> bool"
    other = None
    for index in reversed(range(len(labels) - len(EXPRESSION_STARTS))):
        current = "rest" if index else "miss.matches!in_default.is"
        if other is None:
            other = f"grind only ({current}.is, miss.value-is)"
            continue
        other = f"""elim {current} [
      | inl way ↦ grind only (way.is, miss.value-is)
      | inr rest ↦ {other} ]"""
    if other is None:
        raise ValueError("no non-expression token kinds")
    read = f"""(inr (known.element-value.value, grind default_tactic,
    elim known.matches!match-kind.branch [
      | inl hit ↦ grind only (hit.matches!in-Name.is, hit.value-is)
      | inr miss ↦ {other} ]))"""
    paths(target, "parser", "cannot_start_expression", signature, "ExpressionStart", "Checked", "expression_model",
          ("-then-pos-len",), ("state.now", "pos", "budget"),
          evidence={"-then-pos-len": "(inl (grind default_tactic))", "": read})


def attach(target, lean, records, definitions, paths):
    types = native_cases.enums(lean, records)
    (_, _, labels), = types["TokenKind"]
    expression(target, labels, paths)
    ops = {row["lean"]: f"{prefix}.{row['name']}" for prefix, rows in definitions.items()
           for row in rows if row["kind"] == "def"}
    blocks = [HEADER]
    for module, name, minimum, negative, tokens in PREDICATES:
        op = ops[f"seedbed_python.parser.{module}.{name}"]
        predicate, tests = chain(tokens.split(), labels, negative)
        blocks.append(proof(name, op, minimum, predicate, tests))
        args = ("state.now", "pos")
        suffix = ""
        if minimum is not None:
            args += ("budget",)
            suffix = ", budget: usize"
        signature = f"fn {name}(state: &Parser, pos: usize{suffix}) -> bool"
        paths(target, f"parser/{module}", name, signature, "Guards", f"Model-{name}", f"link-{name}", (), args)
    for module, name, arg, label in SELECTORS:
        op = ops[f"seedbed_python.parser.{module}.{name}"]
        key = f"{module}-{name}"
        blocks.append(selector(module, key, op, label, types, labels))
        signature = f"fn {name}(state: &Parser, pos: usize, {arg}: {label}) -> bool"
        paths(target, f"parser/{module}", name, signature, "Guards", f"Model-{key}", f"link-{key}", (),
              ("state.now", "pos", arg))
    (target / "specs/Guards.antt").write_text("\n".join(blocks))
