import re

import link_rattle as link

RULES = {
    "PatternRule1": ("parse-complex_number", "parse_signed_number", "parse_signed_real_number",
                     "parse_real_number", "parse_imaginary_number", "parse_capture_pattern",
                     "parse-pattern_capture_target"),
    "PatternRule2": ("parse_wildcard_pattern", "parse-value-pattern", "parse-attr", "parse-name_or_attr", "parse-star-pattern",
                     "parse_double_star-pattern"),
    "DefinitionRule": ("parse_func_type_comment",),
    "ImportRule": ("parse_import_name", "parse_import_from", "parse_import_from_targets", "parse_import_from_as_name",
                   "parse_import_from_as_names", "parse-dotted-name", "parse-dotted_as_name", "parse-dotted_as_names"),
    "LambdaRule": ("parse-lambda-param", "parse-lambda-param_no_default", "parse-lambda-kwds",
                   "parse-lambda-slash_no_default"),
    "StatementRule": ("parse-pass_stmt", "parse_break_stmt", "parse_continue_stmt", "parse-augassign", "parse_import_stmt",
                      "parse_global_stmt", "parse_nonlocal_stmt"),
    "StringRule": ("parse-fstring-conversion", "parse-string"),
    "TargetRule": ("parse_t_lookahead",),
}

SIGNATURE = """pub(super) fn parse(
        self,
        source: &[u8],
        state: &mut Parser,
        pos: usize,
        budget: usize,
    ) -> Step<RuleValue>"""

SPECS = """use ml.SeedbedPython.Types as model
use ml.SeedbedPython.FunsPart023 as early
use ml.SeedbedPython.FunsPart024 as late
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.RuleValues use Domain, Free, Call, Cases, select
from std.Path use refl, ◌≡◌
"""

IMPORTS = """use ml.SeedbedPython.Types as model
use ml.SeedbedPython.FunsPart001 as leaf
use ml.SeedbedPython.FunsPart022 as definition
use ml.SeedbedPython.FunsPart023 as early
use ml.SeedbedPython.FunsPart024 as late
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Arena use word_code
from Rattle.seedbed_python.specs.FileTail use values
from Rattle.seedbed_python.specs.RuleValues use dispatch as rule_call
from ml.Aeneas.Std.Alloc.Vec.Root use Aeneas-Std-alloc-vec-Vec-coded as Vec-coded
from ml.Init.Prelude use PUnit-coded
"""

CONVERSIONS = {
    "from_node": "word_code project.tree-NodeId early.from_node",
    "from_nodes": "(Vec-coded ⦃cα = word_code⦄) values early.from_nodes",
    "from_operator": "model.Operator-coded project.tree-Operator late.from_operator",
    "from_lookahead": "(PUnit-coded {0}) (λ _. tt) late.from_lookahead",
}


def branches(arms, match="self"):
    body = arms[-1]
    binder = "way"
    for i in reversed(range(len(arms) - 1)):
        value = "more" if i else f"known.match-{match}.branch"
        body = f"elim {value} [\n      | inl way ↦ {arms[i]}\n      | inr {binder} ↦ {body} ]"
        binder = "more"
    return f"({body})"


def evidence(owner, fn, adapter, field, model):
    if owner == "ImportRule" or fn in {"parse_import_stmt", "parse_attr", "parse_name_or_attr", "parse_value_pattern"}:
        part = {"parse_import_from_as_name": "leaf", "parse_dotted_name": "early"}.get(fn, "late")
    else:
        part = "definition" if fn == "parse_func_type_comment" else "leaf"
    parsed = f"way.{fn}.ensures.model"
    uses_source = (owner.startswith("Pattern") or (owner == "ImportRule" and part != "leaf")
                   or fn in {"parse_lambda_param_no_default", "parse_lambda_kwds", "parse_lambda_slash_no_default",
                             "parse_import_stmt", "parse_string"})
    if not uses_source:
        depth = "" if fn == "parse_augassign" else " depth"
        parsed = f"(λ src s p d _ same pos depth. {parsed} src s p d same pos{depth})"
    return f"""rule_call {CONVERSIONS[adapter]} {part}.{model}
          known.args.source.now known.args.state.old known.args.state.new known.args.pos known.args.budget
          way.{fn}.result way.{field}.result {parsed} way.{field}.ensures.model"""


def constructor(owner, leaf):
    tag = "String" if leaf == "string" else leaf
    return f"model.{owner}-{tag}-con"


def outer(target, paths, source):
    groups = {owner.replace("Rule", ""): owner for owner in RULES}
    variants = re.findall(r"Self::(\w+)\(rule\) => rule\.parse\(", source.split("impl Rule {", 1)[1])
    if not groups.keys() <= set(variants):
        raise ValueError("missing rule group")
    cases = []
    specs = "\nabbrev pub Rule : rt.parser-dispatch-Rule → Domain\n"
    for variant in variants:
        proof = "tt"
        if variant in groups:
            specs += f"Rule (rt.parser-dispatch-Rule.{variant} k) = {groups[variant]} k\n"
            proof = f"way.parse-in-{variant}.ensures.model"
        cases.append(f"(_, _, way.in-{variant}.is, way.value-is, {proof})")
    specs += """Rule _ = Free

pub select_Rule : Cases Rule
select_Rule = select Rule

pub data Covered : model.seedbed_python-parser-dispatch-Rule → Type 0 where
"""
    proofs = """
pub resolve : (k : model.seedbed_python-parser-dispatch-Rule) → Covered k →
    Rule (project.parser-dispatch-Rule k) ≡ Call (late.Rule-parse k)
"""
    for variant, owner in groups.items():
        tag = variant if variant == "String" else variant.lower()
        for name in RULES[owner]:
            leaf = name.replace("-", "_").removeprefix("parse_")
            specs += f"  cover_{leaf} : Covered (model.Rule-{tag}-con {constructor(owner, leaf)})\n"
            proofs += f"resolve _ cover_{leaf} = refl\n"
    paths(target, "parser/dispatch", "parse", SIGNATURE, "RuleCalls", "Rule", "select_Rule", (),
          ("self", "source.now", "state.old", "state.new", "pos", "budget"), owner="Rule", recursive=True,
          evidence=branches(cases))
    return specs + proofs


def public_rule(target, paths):
    signature = """pub fn parse_rule(
    source: &[u8],
    tokens: &[Token],
    rule: Rule,
) -> Result<Option<RuleMatch>, ParseError>"""

    def called(value, result):
        return f"""inr (known.in_ok-state.field-0, known.borrow-parse.new, known.in_ok-state.is,
          known.parse-found.result, {value}, known.parse-found.ensures.model, grind default_tactic, {result})"""

    hit = called("Ok (Some way.in-Some.field-0)",
                 "(way.end_offset-end.result, way.end_offset-end.ensures.model, way.value-is)")
    miss = called("Ok None", "way.value-is")
    evidence = {
        "-in_err-state": "(inl (known.in_err-state.field-0, known.in_err-state.is, grind default_tactic))",
        "-in_err-found": "(" + called("Err known.in_err-found.field-0", "grind default_tactic") + ")",
        "": f"(elim known.match-found.branch [\n      | inl way ↦ {hit}\n      | inr way ↦ {miss} ])",
    }
    paths(target, "parser", "parse_rule", signature, "PublicRule", "Public", "public_rule",
          ("-in_err-state", "-in_err-found"), ("source.now", "tokens.now", "rule"),
          witnesses=("start_parser-state.result", "start_parser-state.ensures.model"), evidence=evidence)


def attach(target, paths):
    source = (target / "src/parser/dispatch.rt").read_text()
    specs = SPECS
    for owner, names in RULES.items():
        native = f"rt.parser-dispatch-{owner}"
        part = "early" if owner in ("PatternRule1", "DefinitionRule") else "late"
        table = {name.replace("-", "_"): name for name in names}
        specs += f"\nabbrev pub {owner} : {native} → Domain\n"
        block = source.split(f"impl {owner} {{", 1)[1].split("\n}", 1)[0]
        arms = re.findall(r"Self::(\w+)\s*=>[\s{]*(from_\w+)\(\s*\w+::(parse_\w+)", block)
        if len(arms) != block.count("Self::"):
            raise ValueError(f"unexpected dispatch branch in {owner}")
        cases = []
        seen = set()
        for variant, adapter, fn in arms:
            field = f"{adapter}-in-{variant}" if adapter in seen else adapter
            seen.add(adapter)
            proof = "tt"
            if fn in table:
                if variant != fn.removeprefix("parse_").title().replace("_", ""):
                    raise ValueError(f"{owner}.{variant} calls {fn}")
                ctor = constructor(owner, fn.removeprefix("parse_"))
                specs += f"{owner} {native}.{variant} = Call ({part}.{owner}-parse {ctor})\n"
                proof = evidence(owner, fn, adapter, field, table.pop(fn))
            cases.append(f"(_, _, way.in-{variant}.is, way.value-is, {proof})")
        if table:
            raise ValueError(f"missing {owner} dispatch for {sorted(table)}")
        if len(arms) != len(names):
            specs += f"{owner} _ = Free\n"
        specs += f"\npub select_{owner} : Cases {owner}\nselect_{owner} = select {owner}\n"
        paths(target, "parser/dispatch", "parse", SIGNATURE, "RuleCalls", owner, f"select_{owner}", (),
              ("self", "source.now", "state.old", "state.new", "pos", "budget"), owner=owner, recursive=True,
              evidence=branches(cases))
    (target / "specs/RuleCalls.antt").write_text(specs + outer(target, paths, source))
    lib = target / "proofs/Lib.antt"
    anchor = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(lib.read_text(), anchor, IMPORTS + anchor))
    public_rule(target, paths)
