import link_rattle as link


READERS = (
    ("pair_names", "Names", "name", "names", "NodeId", "arg"),
    ("pair_defaults", "Defaults", "default", "values", "NodeId", None),
    ("pair_optional_defaults", "Slots", "slot", "values", "Option<NodeId>", "value"),
    ("present_nodes", "Present", "present", "found", "NodeId", None),
)


def preserve(select, arg, field):
    call = f"collect.{select} known.args.{arg}.now known.loop-index.index known.element-{arg}.value"
    found = f"known.element-{arg}.is"
    if field:
        return f"""let step = collect.keep_item {call} known.element-{arg}.value.{field} {found} refl in
    grind (with_elements, step)"""
    local = "value" if arg == "pairs" else "item"
    return f"""elim known.after-match-{local}.branch [
      | inl way ↦
          let step = collect.keep_item {call} way.in-Some.field-0 {found} way.in-Some.is in
          grind (with_elements, step)
      | inr way ↦
          let step = collect.drop_item {call} {found} way.in-None.is in
          grind (with_elements, step)
    ]"""


def attach(target, paths):
    module = "Rattle.seedbed_python.specs.Collect"
    lib = target / "proofs/Lib.antt"
    file = target / "proofs/Invariants.antt"
    header = f"use {module} as collect\n"
    invariants = header + "from std.List use filter_map\n" + file.read_text()
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(lib.read_text(), needs, header + needs))
    for name, model, select, output, result, field in READERS:
        pattern = name == "present_nodes"
        arg = "items" if pattern else "pairs"
        source = "parser/pattern" if pattern else "parser/action"
        visibility = "" if pattern else "pub(super) "
        item = "Option<NodeId>" if pattern else "NameDefaultPair"
        signature = f"{visibility}fn {name}({arg}: &[{item}]) -> Vec<{result}>"
        stem = f"{source.replace('/', '-')}-{name}"
        start = stem + " = record {\n  loop-index = λ "
        new = f"now. now.{output} ≡ filter_map collect.{select} (take now.index now.args.{arg}.now);"
        invariants = link.replace_once(invariants, start + "_. Unit {0};", start + new)
        end = f"""(let done = take_of_length-le known.args.{arg}.now {{i = known.loop-index.index}} (grind) in
        grind only (known.loop-index.invariant, done))"""
        paths(target, source, name, signature, "Collect", model, name + "_model", (), (arg + ".now",),
              evidence=end)
        text = lib.read_text()
        for ending, proof in (
            ("init", f"grind (with_elements, collect.start_collect collect.{select})"),
            ("preserved", preserve(select, arg, field)),
        ):
            goal = f"{stem}-loop-index-{ending}"
            text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
            text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
        lib.write_text(text)
    file.write_text(invariants)


def list_items(target, paths):
    file = target / "proofs/Invariants.antt"
    stem = "parser-action-list_items"
    anchor = stem + " = record {\n  loop-offset = "
    invariant = """λ now. (now.offset ≤ now.count) ×
      (now.items ≡ take now.offset (drop now.start now.args.state.now.arena.lists));"""
    text = link.replace_once(file.read_text(), anchor + "λ _. Unit {0};", anchor + invariant)
    file.write_text("from native.List use drop\n" + text)
    signature = "pub(super) fn list_items(state: &Parser, list: NodeList) -> Vec<NodeId>"
    done = """(let eq = listitems.finished known.args.state.now.arena.lists known.widen-start.result
        known.widen-count.result known.loop-offset.offset known.loop-offset.invariant.0 (grind with_elements) in
      grind only (known.loop-offset.invariant.1, eq, known.widen-start.ensures.value, known.widen-count.ensures.value))"""
    paths(target, "parser/action", "list_items", signature, "ListItems", "Items", "list_items_model",
          (), ("state.now", "list"), evidence=done)
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    imports = "use Rattle.seedbed_python.specs.ListItems as listitems\n"
    text = link.replace_once(lib.read_text(), needs, imports + needs)
    for ending, proof in (
        ("init", "grind with_elements"),
        ("preserved", """let step = listitems.next_item known.args.state.now.arena.lists known.widen-start.result
        known.loop-offset.offset known.element-value.value (grind with_elements) in
    grind (with_elements, step)"""),
    ):
        goal = f"{stem}-loop-offset-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def split_slash(target, paths):
    signature = """fn split_slash(
    without_default: Vec<NodeId>,
    with_default: Option<SlashWithDefault>,
) -> (Vec<NodeId>, Vec<NodeId>)"""
    paths(target, "parser/action", "split_slash", signature, "SlashArguments", "Split", "split_slash_model", (),
          ("without_default", "with_default"), evidence="""(elim known.match-with_default.branch [
      | inl way ↦ (Some way.in-Some.field-0, way.in-Some.is, (way.seq_extend.result, way.pair_names.result,
          grind only (way.seq_extend.ensures.model, way.deref.ensures.value),
          grind only (way.pair_names.ensures.model, way.deref-in-Some.ensures.value),
          grind only (way.seq_extend-in-Some.ensures.model, way.deref-in-Some-2.ensures.value, way.value-is),
          grind only (way.pair_defaults.ensures.model, way.deref-in-Some-3.ensures.value, way.value-is)))
      | inr way ↦ (None, grind only way, (grind only way.value-is,
          grind only (way.new.ensures.value, way.value-is)))
    ])""")


def extend(target, paths):
    file = target / "proofs/Invariants.antt"
    stem = "parser-action-seq_extend"
    start = stem + " = record {\n  loop-index = λ "
    new = "now. now.items ≡ now.args.items ++ take now.index now.args.more.now;"
    file.write_text(link.replace_once(file.read_text(), start + "_. Unit {0};", start + new))
    signature = "pub(super) fn seq_extend(items: Vec<NodeId>, more: &[NodeId]) -> Vec<NodeId>"
    paths(target, "parser/action", "seq_extend", signature, "Extend", "Extend", "seq_extend_model", (),
          ("items", "more.now"), evidence="""(let done = take_of_length-le known.args.more.now
        {i = known.loop-index.index} (grind) in grind only (known.loop-index.invariant, done))
    (grind only (known.ranges-loop-index.items-facts.0, known.wide_words.address_space))""")
    signature = "pub(super) fn seq_insert_in_front(first: NodeId, rest: &[NodeId]) -> Vec<NodeId>"
    paths(target, "parser/action", "seq_insert_in_front", signature, "Extend", "Front", "seq_insert_model", (),
          ("first", "rest.now"), witnesses=("singleton_seq.result", "singleton_seq.ensures.model"),
          evidence="known.seq_extend.ensures.model")
    lib = target / "proofs/Lib.antt"
    text = lib.read_text()
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    for ending, proof in (
        ("init", "grind (with_elements, append-nil)"),
        ("preserved", """let step = take_next known.args.more.now known.loop-index.index known.element-more.is in
    grind (with_elements, step, append_assoc)"""),
    ):
        goal = f"{stem}-loop-index-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)
