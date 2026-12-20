import link_rattle as link


ARGS = "known.args.state.old known.args.state.new known.args.pos known.args.budget _"
EARLY = """let early = known.parse_statements-found.ensures.early
        (grind only (marker.0, known.descend-budget.ensures.value, known.in_ok-budget.is), inr marker.1) in"""
EMPTY = """elim known.match-found.branch [
      | inl way ↦ absurd (grind only (early.0, known.in_ok-found.is, way.in-Some.is))
      | inr way ↦ (early.1, grind only (known.deref.ensures.value, way.new.ensures.value, way.value-field-0-is),
          way.value-field-1-is)
    ]"""


def arguments(label, call, branch):
    variant = "err" if branch == label else "ok"
    tag = variant.title()
    value = f"known.in_{variant}-{label}"
    state = "known.borrow-parse_statements.new" if not call else "known.borrow-add_list.new"
    items = "known.deref.result.now" if not call else "[]"
    eq = "refl" if not call else "(grind only (known.deref-2.ensures.value, known.new-2.ensures.value))"
    return f"""(known.borrow-add_list{call}.new, {tag} {value}.field-0,
       change_list {state} known.borrow-add_list{call}.new known.deref{call}.result.now
         {items} known.add_list-{label}.result ({tag} {value}.field-0)
         known.add_list-{label}.ensures.model {eq} {value}.is,"""


def witness(branch):
    rest = "known.finish.ensures.model" if not branch else "(refl, known.end-state)"
    if branch != "body":
        rest = arguments("type_ignores", "-2", branch) + "\n       " + rest + ")"
    calls = arguments("body", "", branch) + "\n       " + rest + ")"
    return f"""after_statements {ARGS}
    known.borrow-parse_statements.new known.deref.result.now known.match-found.value-field-1
    {calls}
    (λ marker. {EARLY}
      {EMPTY})"""


def attach(target):
    source = target / "src/parser/statement.rt"
    name = "pub(super) fn parse_file(\n"
    module = "Rattle.seedbed_python.specs.EmptyFile"
    text = link.replace_once(source.read_text(), name, f"ghost {{ use {module} as file }};\n\n{name}")
    start = text.index(name)
    end = text.index("\n{\n", start)
    old = text[start:end]
    clause = "    ensures model { file.File state.old state.new pos budget result }\n"
    new = link.replace_once(old, "    total_if", clause + "    total_if")
    new = link.replace_once(new, "¬ (specs.ValidMemo state.old) }",
                            "¬ (specs.ValidMemo state.old) × ¬ (file.Marker state.old pos budget) }")
    source.write_text(text[:start] + new + text[end:])
    proofs = {
        "-in_err-budget": f"""file_model {ARGS} (λ marker.
    absurd (grind only (marker.0, known.descend-budget.ensures.value, known.in_err-budget.is)))""",
        "-in_err-found": f"""file_model {ARGS} (λ marker.
    {EARLY}
    absurd (grind only (early.0, known.in_err-found.is)))""",
        "-then-not-at": f"""file_model {ARGS} (λ marker.
    {EARLY}
    elim known.match-found.branch [
      | inl way ↦ absurd (grind only (early.0, known.in_ok-found.is, way.in-Some.is))
      | inr way ↦ absurd (grind only (early.1, way.value-field-1-is, marker.1, known.at.ensures.value, known.if-not-at.is))
    ])""",
        "-in_err-body": witness("body"),
        "-in_err-type_ignores": witness("type_ignores"),
        "": witness(""),
    }
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    imports = f"from {module} use file_model, after_statements, change_list\nfrom std.List use []\nfrom std.Path use refl\n"
    text = link.replace_once(lib.read_text(), needs, imports + needs)
    for branch, proof in proofs.items():
        goal = f"parser-statement-parse_file-returns{branch}-clause-model"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)


def public(target):
    source = target / "src/parser/statement.rt"
    clause = "    ensures model { file.File state.old state.new pos budget result }"
    present = "    ensures present { file.Marker state.old pos budget → ¬ (result ≡ Ok None) }"
    source.write_text(link.replace_once(source.read_text(), clause, clause + "\n" + present))
    parser = target / "src/parser.rt"
    module = "Rattle.seedbed_python.specs.EmptyParse"
    header = "ghost { use Rattle.seedbed_python.specs.Early as early };"
    text = link.replace_once(parser.read_text(), header, f"ghost {{ use {module} as emptyparse }};\n{header}")
    base = "    ensures model { early.Parse tokens.now result }"
    extra = "    ensures empty { emptyparse.Empty tokens.now result }"
    parser.write_text(link.replace_once(text, base, base + "\n" + extra))
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use rejected, parse_empty\n{needs}")
    args = "known.args.tokens.now _ known.start_parser-state.result"
    start = "known.start_parser-state.ensures.model"
    run = f"""parse_empty {args}
    known.in_ok-state.field-0 known.borrow-parse_file.new known.parse_file-found.result
    {start} known.in_ok-state.is
    known.parse_file-found.ensures.model known.parse_file-found.ensures.present
    (grind only (known.start_parser-state.ensures.unnamed-2, known.in_ok-state.is))"""
    proofs = {
        "-in_err-state": f"rejected {args} known.in_err-state.field-0 {start} known.in_err-state.is refl",
        "-in_err-found": run + " (grind only known.in_err-found.is)",
        "-in_err-refusal": run + " (grind only (known.in_ok-found.is, known.in-None.is))",
        "": run + """
    (elim known.match-found.branch [
      | inl way ↦ grind only (known.in_ok-found.is, way.in-Some.is, way.value-is)
      | inr way ↦ grind only (known.in_ok-found.is, way.in-None.is)
    ])""",
    }
    for branch, proof in proofs.items():
        goal = f"parser-parse-returns{branch}-clause-empty"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)
