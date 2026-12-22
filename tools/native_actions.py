def allocations(fields, finish="known.finish_solid.ensures.model", initial="known.args.state.old"):
    def witness(failed):
        last = "(refl, known.end-state)" if failed else finish
        state = initial
        actions = []
        derefs = 0
        for index, (label, items) in enumerate(fields, 1):
            suffix = "" if index == 1 else f"-{index}"
            mid = f"known.borrow-add_list{suffix}.new"
            call = f"known.add_list-{label}"
            if "." in items:
                derefs += 1
                deref = "known.deref" + ("" if derefs == 1 else f"-{derefs}")
                source = f"{deref}.result.now"
                same = f"{deref}.ensures.value"
            else:
                source = f"known.args.{items}.now"
                same = "refl"
            arg, dot, field = items.partition(".")
            dest = f"known.args.{arg}.now" + dot + field
            variant = "err" if label == failed else "ok"
            path = f"known.in_{variant}-{label}"
            value = f"{variant.title()} {path}.field-0"
            actions.append(f"""({mid}, {value},
        change_list {state} {mid} {source} {dest}
            {call}.result ({value}) {call}.ensures.model {same} {path}.is,
        """)
            if failed == label:
                break
            state = mid
        return "".join(actions) + last + ")" * len(actions)

    return {f"-in_err-{label}": witness(label) for label, _ in fields} | {"": witness(None)}


def attach(target, paths):
    for name in ("if", "while"):
        signature = f"""fn finish_{name}(
    state: &mut Parser,
    pos: usize,
    head: &Branch,
    orelse: &[NodeId],
    end: usize,
) -> Step<NodeId>"""
        facts = allocations((("body", "head.body"), ("orelse", "orelse")))
        paths(target, "parser/compound", f"finish_{name}", signature, "ActionPlan", name.title(),
              f"finish_{name}_model", tuple(k for k in facts if k),
              ("state.old", "state.new", "pos", "head.now", "orelse.now", "end"), evidence=facts)
    loop = """fn finish_for(
    state: &mut Parser,
    pos: usize,
    parts: &ForParts,
    orelse: &[NodeId],
    end: usize,
) -> Step<NodeId>"""
    facts = allocations((("body", "parts.body"), ("orelse", "orelse")),
                        select("match-flavor", "in-Plain", "in-Async"))
    paths(target, "parser/compound", "finish_for", loop, "CompoundActions", "For", "finish_for_model",
          tuple(k for k in facts if k), ("state.old", "state.new", "pos", "parts.now", "orelse.now", "end"),
          evidence=facts)
    attempt = "fn finish_try(state: &mut Parser, pos: usize, parts: &TryParts, tail: &TryTail) -> Step<NodeId>"
    facts = allocations((("body", "parts.body"), ("handlers", "parts.handlers"),
                         ("orelse", "tail.orelse"), ("finalbody", "tail.finalbody")),
                        select("if-star", "if-star", "if-star"))
    paths(target, "parser/compound", "finish_try", attempt, "CompoundActions", "Try", "finish_try_model",
          tuple(k for k in facts if k), ("state.old", "state.new", "pos", "parts.now", "tail.now"), evidence=facts)


def select(branch, left, right):
    return f"""elim known.{branch}.branch [
          | inl way ↦ grind only (way.{left}.is, way.kind-is, known.finish_solid.ensures.model)
          | inr way ↦ grind only (way.{right}.is, way.kind-is, known.finish_solid.ensures.model)
        ]"""


def spans(target, paths):
    class_def = """fn finish_class(
    state: &mut Parser,
    parts: &ClassParts,
    decorators: &[NodeId],
    span: (usize, usize),
) -> Step<NodeId>"""
    facts = allocations((("bases", "parts.bases"), ("keywords", "parts.keywords"), ("body", "parts.body"),
                         ("decorator_list", "decorators"), ("type_params", "parts.type_params")))
    paths(target, "parser/definition", "finish_class", class_def, "SpanActions", "Class", "finish_class_model",
          tuple(k for k in facts if k), ("state.old", "state.new", "parts.now", "decorators.now", "span"),
          evidence=facts)
    compare = """fn finish_compare(
    state: &mut Parser,
    left: NodeId,
    ops: &[CmpOperator],
    comparators: &[NodeId],
    span: (usize, usize),
) -> Step<NodeId>"""
    first = "known.borrow-add_cmp_operators.new"
    rest = allocations((("comparators", "comparators"),), "known.finish.ensures.model", first)
    facts = {}
    for label, term in {"-in_err-ops": "(refl, known.end-state)", **rest}.items():
        variant = "err" if label == "-in_err-ops" else "ok"
        path = f"known.in_{variant}-ops"
        facts[label] = f"""({first}, {variant.title()} {path}.field-0,
        grind only ({path}.is, known.add_cmp_operators-ops.ensures.model), {term})"""
    paths(target, "parser/expression", "finish_compare", compare, "SpanActions", "Compare", "finish_compare_model",
          tuple(k for k in facts if k), ("state.old", "state.new", "left", "ops.now", "comparators.now", "span"),
          evidence=facts)


def arguments(target, paths):
    pair = "pub(super) fn name_default_pair(arg: NodeId, value: Option<NodeId>) -> NameDefaultPair"
    slash = """pub(super) fn slash_with_default(
    plain_names: Vec<NodeId>,
    names_with_defaults: Vec<NameDefaultPair>,
) -> SlashWithDefault"""
    star = """pub(super) fn star_etc(
    vararg: Option<NodeId>,
    kwonlyargs: Vec<NameDefaultPair>,
    kwarg: Option<NodeId>,
) -> StarEtc"""
    parts = "pub(super) fn empty_parts() -> ArgumentParts"
    empty = "fn empty_pairs() -> (Vec<Option<NodeId>>, Vec<NodeId>)"
    pattern = "fn no_arguments() -> ClassArguments"
    definition = "fn class_arguments_of(arguments: (Vec<NodeId>, Vec<NodeId>)) -> ClassArguments"
    for module, name, signature, model, args in (
        ("action", "name_default_pair", pair, "Pair", ("arg", "value")),
        ("action", "slash_with_default", slash, "Slash", ("plain_names", "names_with_defaults")),
        ("action", "star_etc", star, "Star", ("vararg", "kwonlyargs", "kwarg")),
        ("action", "empty_parts", parts, "Parts", ()),
        ("pattern", "empty_pairs", empty, "Empty", ()),
        ("pattern", "no_arguments", pattern, "Pattern", ()),
        ("definition", "class_arguments_of", definition, "Class", ("arguments",)),
    ):
        witness = ("empty_pairs.result", "empty_pairs.ensures.model") if name == "no_arguments" else ()
        paths(target, f"parser/{module}", name, signature, "ArgumentValues", model, name + "_model", (), args,
              witnesses=witness)
