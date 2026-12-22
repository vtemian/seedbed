def allocations(fields, finish="finish_solid"):
    def witness(failed):
        last = "(refl, known.end-state)" if failed else f"known.{finish}.ensures.model"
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
