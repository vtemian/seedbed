def allocations(fields, finish="known.finish_solid.ensures.model"):
    def witness(failed):
        last = "(refl, known.end-state)" if failed else finish
        state = "known.args.state.old"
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
