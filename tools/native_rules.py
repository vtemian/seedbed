import re

import link_rattle as link

RULES = {
    "PatternRule1": ("parse-complex_number", "parse_signed_number", "parse_signed_real_number",
                     "parse_real_number", "parse_imaginary_number", "parse_capture_pattern",
                     "parse-pattern_capture_target"),
    "PatternRule2": ("parse_wildcard_pattern", "parse-star-pattern", "parse_double_star-pattern"),
    "DefinitionRule": ("parse_func_type_comment",),
    "StatementRule": ("parse-pass_stmt", "parse_break_stmt", "parse_continue_stmt", "parse-augassign"),
    "StringRule": ("parse-fstring-conversion",),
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
from Rattle.seedbed_python.specs.RuleValues use Domain, Free, Call, Cases, select
"""

IMPORTS = """use ml.SeedbedPython.Types as model
use ml.SeedbedPython.FunsPart001 as leaf
use ml.SeedbedPython.FunsPart022 as definition
use ml.SeedbedPython.FunsPart023 as early
use ml.SeedbedPython.FunsPart024 as late
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Arena use word_code
from Rattle.seedbed_python.specs.RuleValues use dispatch as rule_call
from ml.Init.Prelude use PUnit-coded
"""

CONVERSIONS = {
    "from_node": "word_code project.tree-NodeId early.from_node",
    "from_operator": "model.Operator-coded project.tree-Operator late.from_operator",
    "from_lookahead": "(PUnit-coded {0}) (λ _. tt) late.from_lookahead",
}


def branches(arms):
    body = arms[-1]
    binder = "way"
    for i in reversed(range(len(arms) - 1)):
        value = "more" if i else "known.match-self.branch"
        body = f"elim {value} [\n      | inl way ↦ {arms[i]}\n      | inr {binder} ↦ {body} ]"
        binder = "more"
    return f"({body})"


def evidence(owner, fn, adapter, field, model):
    part = "definition" if fn == "parse_func_type_comment" else "leaf"
    parsed = f"way.{fn}.ensures.model"
    if not owner.startswith("Pattern"):
        depth = "" if fn == "parse_augassign" else " depth"
        parsed = f"(λ src s p d _ same pos depth. {parsed} src s p d same pos{depth})"
    return f"""rule_call {CONVERSIONS[adapter]} {part}.{model}
          known.args.source.now known.args.state.old known.args.state.new known.args.pos known.args.budget
          way.{fn}.result way.{field}.result {parsed} way.{field}.ensures.model"""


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
                ctor = f"model.{owner}-{fn.removeprefix('parse_')}-con"
                specs += f"{owner} {native}.{variant} = Call ({part}.{owner}-parse {ctor})\n"
                proof = evidence(owner, fn, adapter, field, table.pop(fn))
            cases.append(f"(_, _, way.in-{variant}.is, way.value-is, {proof})")
        if table:
            raise ValueError(f"missing {owner} dispatch for {sorted(table)}")
        specs += f"{owner} _ = Free\n\npub select_{owner} : Cases {owner}\nselect_{owner} = select {owner}\n"
        paths(target, "parser/dispatch", "parse", SIGNATURE, "RuleCalls", owner, f"select_{owner}", (),
              ("self", "source.now", "state.old", "state.new", "pos", "budget"), owner=owner, recursive=True,
              evidence=branches(cases))
    (target / "specs/RuleCalls.antt").write_text(specs)
    lib = target / "proofs/Lib.antt"
    anchor = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(lib.read_text(), anchor, IMPORTS + anchor))
