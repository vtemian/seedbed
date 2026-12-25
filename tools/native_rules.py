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

READY = {
    ("model", "n"): (
        "args kwargs for_if_clauses for_if_clause double_starred_kvpairs double_starred_kvpair "
        "kvpair arguments patterns pattern as_pattern or_pattern maybe_star_pattern "
        "mapping_pattern items_pattern key_value_pattern class_pattern keyword_patterns "
        "keyword_pattern"),
    ("slice", "n"): (
        "starred_expression slice"),
    ("argument", "n"): (
        "kwarg_or_starred"),
    ("argument", ""): (
        "kwarg_or_double_starred"),
    ("action", "n"): (
        "block if_stmt else_block while_stmt for_stmt with_stmt try_stmt except_block "
        "except_star_block finally_block function_def function_def_raw class_def class_def_raw "
        "match_stmt case_block statements statement"),
    ("action", ""): (
        "decorators with_item subject_expr file simple_stmts del_stmt"),
    ("action", "nn"): (
        "elif_stmt"),
    ("stars", "n"): (
        "star_expressions"),
    ("star", "n"): (
        "star_expression"),
    ("whole", ""): (
        "expression bitwise_or primary simple_stmt t_primary"),
    ("named", ""): (
        "named_expression assignment_expression star_named_expression"),
    ("logic", ""): (
        "disjunction conjunction"),
    ("prefix", "n"): (
        "inversion factor"),
    ("chain", ""): (
        "comparison"),
    ("binary", "n"): (
        "bitwise_xor bitwise_and shift_expr sum term"),
    ("power", "n"): (
        "power"),
    ("built", ""): (
        "await_primary"),
    ("display", ""): (
        "atom tuple list set"),
    ("edge", ""): (
        "group annotation star_annotation default guard type_param_bound type_param_default "
        "type_param_starred_default"),
    ("lambda", "n"): (
        "lambdef"),
    ("model", ""): (
        "compare_op_bitwise_or_pair eq_bitwise_or noteq_bitwise_or lte_bitwise_or lt_bitwise_or "
        "gte_bitwise_or gt_bitwise_or notin_bitwise_or in_bitwise_or isnot_bitwise_or "
        "is_bitwise_or lambda_params lambda_parameters lambda_slash_with_default lambda_star_etc "
        "lambda_param_with_default lambda_param_maybe_default params parameters slash_no_default "
        "slash_with_default star_etc kwds param_no_default param_no_default_star_annotation "
        "param_with_default param_maybe_default param param_star_annotation"),
    ("tuple", "n"): (
        "slices expressions"),
    ("comprehension", "n"): (
        "genexp listcomp dictcomp setcomp"),
    ("display", "n"): (
        "dict sequence_pattern"),
    ("emission", "n"): (
        "yield_expr yield_stmt annotated_rhs"),
    ("gather", ""): (
        "star_named_expressions"),
    ("patterns", "d"): (
        "closed_pattern"),
    ("literal", ""): (
        "literal_pattern literal_expr"),
    ("edge", "n"): (
        "group_pattern"),
    ("gather", "n"): (
        "open_sequence_pattern maybe_sequence_pattern positional_patterns star_targets_list_seq "
        "star_targets_tuple_seq del_targets"),
    ("action", "d"): (
        "compound_stmt"),
    ("alias", ""): (
        "type_alias"),
    ("suffix", ""): (
        "raise_stmt assert_stmt"),
    ("assignment", "n"): (
        "assignment"),
    ("value_node", "n"): (
        "return_stmt"),
    ("strings", ""): (
        "strings"),
    ("model", "d"): (
        "fstring fstring_middle fstring_replacement_field fstring_full_format_spec "
        "fstring_format_spec tstring tstring_middle tstring_replacement_field "
        "tstring_full_format_spec tstring_format_spec tstring_format_spec_replacement_field"),
    ("targets", "n"): (
        "star_targets star_target"),
    ("targets", "d"): (
        "target_with_star_atom del_target"),
    ("target_atom", "n"): (
        "star_atom del_t_atom"),
    ("single", "n"): (
        "single_target"),
    ("final_target", "n"): (
        "single_subscript_attribute_target"),
    ("parameters", ""): (
        "type_params type_param_seq"),
    ("parameter", ""): (
        "type_param"),
}

LEVELS = {"": "", "d": " {d}", "n": " (rule_ready.above {d})", "nn": " (rule_ready.above {d}) (rule_ready.above {d})"}

TAGS = {"string": "String", "statements": "Statements", "pattern": "Pattern", "type_param": "TypeParam",
        "slice": "slice_rule", "power": "Power", "list": "List", "set": "Set", "arguments": "Arguments",
        "slash_with_default": "SlashWithDefault", "star_etc": "StarEtc", "annotation": "Annotation",
        "with_item": "WithItem"}

GROUPS = {"Comprehension": "Comprehension", "String": "String", "TypeParam": "TypeParam"}

EARLY = {"PatternRule1", "DefinitionRule", "TypeParamRule"}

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
from Rattle.seedbed_python.specs.RuleValues use Domain, Call, Cases, select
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
use Rattle.seedbed_python.specs.RuleReady as rule_ready
use Rattle.seedbed_python.specs.RuleValues as rule_values
from ml.Aeneas.Std.Alloc.Vec.Root use Aeneas-Std-alloc-vec-Vec-coded as Vec-coded
from ml.Init.Prelude use PUnit-coded
"""

CONVERSIONS = {
    "from_node": "word_code project.tree-NodeId early.from_node",
    "from_nodes": "(Vec-coded ⦃cα = word_code⦄) values early.from_nodes",
    "from_operator": "model.Operator-coded project.tree-Operator late.from_operator",
    "from_lookahead": "(PUnit-coded {0}) (λ _. tt) late.from_lookahead",
    "from_parameter": "model.NameDefaultPair-coded project.parser-NameDefaultPair late.from_parameter",
    "from_slash_defaults": "model.SlashWithDefault-coded project.parser-SlashWithDefault late.from_slash-defaults",
    "from_star_parameters": "model.StarEtc-coded project.parser-StarEtc late.from_star-parameters",
    "from_arguments": "rule_values.arguments_code rule_values.arguments_view early.from_arguments",
    "from_comparison": "rule_values.comparison_code rule_values.comparison_view late.from_comparison",
    "from_pair": "rule_values.pair_code rule_values.pair_view late.from_pair",
    "from_pairs": "rule_values.pairs_code rule_values.pairs_view early.from_pairs",
}


def branches(arms, match="self"):
    body = arms[-1]
    binder = "way"
    for i in reversed(range(len(arms) - 1)):
        value = "more" if i else f"known.match-{match}.branch"
        body = f"elim {value} [\n      | inl way ↦ {arms[i]}\n      | inr {binder} ↦ {body} ]"
        binder = "more"
    return f"({body})"


def linked(adapter, model, fn, field, parsed):
    return f"""rule_call {CONVERSIONS[adapter]} {model}
          known.args.source.now known.args.state.old known.args.state.new known.args.pos known.args.budget
          way.{fn}.result way.{field}.result {parsed} way.{field}.ensures.model"""


def ready(fn, adapter, field):
    leaf = fn.removeprefix("parse_")
    label, level = next(key for key, names in READY.items() if leaf in names.split())
    level = LEVELS[level].format(d="known.args.budget")
    return linked(adapter, "_", fn, field, f"""(way.{fn}.ensures.{label}{level}
              (rule_ready.{leaf}_at known.args.source.now known.args.state.old known.args.pos known.args.budget))""")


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
    return linked(adapter, f"{part}.{model}", fn, field, parsed)


def constructor(owner, leaf):
    return f"model.{owner}-{TAGS.get(leaf, leaf)}-con"


def outer(target, paths, source, rules):
    variants = re.findall(r"Self::(\w+)\(rule\) => rule\.parse\(", source.split("impl Rule {", 1)[1])
    groups = {}
    for owner in rules:
        name = re.sub(r"Rule(\d?)$", r"\1", owner)
        groups[name] = owner
    if groups.keys() != set(variants):
        raise ValueError("unexpected rule groups")
    calls = ["parse", *(f"parse-in-{variant}" for variant in variants[1:])]
    cases = [f"(_, _, way.in-{variant}.is, way.value-is, way.{call}.ensures.model)"
             for variant, call in zip(variants, calls, strict=True)]
    specs = "\nabbrev pub Rule : rt.parser-dispatch-Rule → Domain\n"
    specs += "".join(f"Rule (rt.parser-dispatch-Rule.{variant} k) = {groups[variant]} k\n" for variant in variants)
    specs += """
pub select_Rule : Cases Rule
select_Rule = select Rule

pub resolve : (k : model.seedbed_python-parser-dispatch-Rule) →
    Rule (project.parser-dispatch-Rule k) ≡ Call (late.Rule-parse k)
"""
    for variant in variants:
        owner = groups[variant]
        tag = GROUPS.get(variant, variant.lower())
        specs += "".join(f"resolve (model.Rule-{tag}-con {constructor(owner, leaf)}) = refl\n" for leaf in rules[owner])
    paths(target, "parser/dispatch", "parse", SIGNATURE, "RuleCalls", "Rule", "select_Rule", (),
          ("self", "source.now", "state.old", "state.new", "pos", "budget"), owner="Rule", recursive=True,
          evidence=branches(cases))
    return specs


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
    known = {leaf for names in READY.values() for leaf in names.split()}
    rules = {}
    for owner in re.findall(r"impl (\w+Rule\d?) \{", source):
        native = f"rt.parser-dispatch-{owner}"
        part = "early" if owner in EARLY else "late"
        table = {name.replace("-", "_"): name for name in RULES.get(owner, ())}
        specs += f"\nabbrev pub {owner} : {native} → Domain\n"
        block = source.split(f"impl {owner} {{", 1)[1].split("\n}", 1)[0]
        arms = re.findall(r"Self::(\w+)\s*=>[\s{]*(from_\w+)\(\s*\w+::(parse_\w+)", block)
        if len(arms) != block.count("Self::"):
            raise ValueError(f"unexpected dispatch branch in {owner}")
        cases = []
        seen = set()
        rules[owner] = []
        for variant, adapter, fn in arms:
            leaf = fn.removeprefix("parse_")
            if variant.removesuffix("Rule") != leaf.title().replace("_", ""):
                raise ValueError(f"{owner}.{variant} calls {fn}")
            field = f"{adapter}-in-{variant}" if adapter in seen else adapter
            seen.add(adapter)
            rules[owner].append(leaf)
            specs += f"{owner} {native}.{variant} = Call ({part}.{owner}-parse {constructor(owner, leaf)})\n"
            if fn in table:
                proof = evidence(owner, fn, adapter, field, table.pop(fn))
            else:
                proof = ready(fn, adapter, field)
                known.remove(leaf)
            cases.append(f"(_, _, way.in-{variant}.is, way.value-is, {proof})")
        if table:
            raise ValueError(f"missing {owner} dispatch for {sorted(table)}")
        specs += f"\npub select_{owner} : Cases {owner}\nselect_{owner} = select {owner}\n"
        paths(target, "parser/dispatch", "parse", SIGNATURE, "RuleCalls", owner, f"select_{owner}", (),
              ("self", "source.now", "state.old", "state.new", "pos", "budget"), owner=owner, recursive=True,
              evidence=branches(cases))
    if known:
        raise ValueError(f"missing dispatch for {sorted(known)}")
    (target / "specs/RuleCalls.antt").write_text(specs + outer(target, paths, source, rules))
    lib = target / "proofs/Lib.antt"
    anchor = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(lib.read_text(), anchor, IMPORTS + anchor))
    public_rule(target, paths)
