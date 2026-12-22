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
