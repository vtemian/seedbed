import link_rattle as link
import native_choices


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


def allocations(branch):
    rest = "known.finish.ensures.model" if not branch else "(refl, known.end-state)"
    if branch != "body":
        rest = arguments("type_ignores", "-2", branch) + "\n       " + rest + ")"
    return arguments("body", "", branch) + "\n       " + rest + ")"


def witness(branch):
    return f"""after_statements {ARGS}
    known.borrow-parse_statements.new known.deref.result.now known.match-found.value-field-1
    {allocations(branch)}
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


def pass_file(target, paths, signature, args):
    child = """(λ _. (known.in_ok-budget.field-0, grind default_tactic,
    known.borrow-parse_statements.new, known.parse_statements-found.result,
    known.parse_statements-found.ensures.line, λ found eof. {}))"""
    match = """elim known.match-found.branch [
      | inl way ↦ grind only (found, known.in_ok-found.is, way.in-Some.is, way.value-field-1-is, {})
      | inr way ↦ absurd (grind only (found, known.in_ok-found.is, way.in-None.is))
    ]"""
    evidence = {
        "-in_err-budget": "(λ deep. absurd (grind default_tactic))",
        "-in_err-found": child.format("absurd (grind only (found, known.in_err-found.is))"),
        "-then-not-at": child.format(match.format("eof, known.at.ensures.value, known.if-not-at.is")),
    }
    for branch in ("body", "type_ignores", ""):
        key = f"-in_err-{branch}" if branch else ""
        proof = match.format("way.value-field-0-is, known.deref.ensures.value")
        evidence[key] = child.format(f"""selected known.args.state.old known.borrow-parse_statements.new
    known.args.state.new known.args.pos _ known.deref.result.now known.match-found.value-field-1
    {allocations(branch)}
    ({proof})""")
    paths(target, "parser/statement", "parse_file", signature, "PassFile", "File", "pass_file_model",
          tuple(key for key in evidence if key), args, recursive=True, label="line", evidence=evidence)
    lib = target / "proofs/Lib.antt"
    anchor = "from Rattle.seedbed_python.specs.PassFile use pass_file_model"
    lib.write_text(link.replace_once(lib.read_text(), anchor, anchor + ", selected"))


def batch_file(target, paths, signature, args):
    child = """known.borrow-parse_statements.new, known.parse_statements-found.result,
    known.parse_statements-found.ensures.{}, {}"""
    exits = {"-in_err-found": "inl (known.in_err-found.field-0, known.in_err-found.is, refl, known.end-state)"}
    test = "grind only (known.at.ensures.value, known.if-not-at.is)"
    for branch in (None, "body", "type_ignores", ""):
        if branch is None:
            path = "-then-not-at"
            items = "known.match-found.value-field-0"
            read = ""
            case = f"inr ({test}, known.no_match.ensures.value, known.end-state)"
        else:
            path = f"-in_err-{branch}" if branch else ""
            items = "known.deref.result.now"
            read = ", known.deref.ensures.value"
            case = f"inl ({test}, {allocations(branch)})"
        if branch is None:
            kept = "λ h ok. absurd (grind only (ok, known.no_match.ensures.value))"
        elif branch:
            kept = "λ h ok. absurd (grind only ok)"
        else:
            lists = """known.add_list-body.ensures.unnamed-2, known.in_ok-body.is,
              known.add_list-type_ignores.ensures.unnamed-2, known.in_ok-type_ignores.is"""
            kept = f"""finish_flat known.borrow-parse_statements.new known.args.state.new _
          known.in_ok-body.field-0 known.in_ok-type_ignores.field-0
          (λ h ok. (grind only ({lists}, known.finish.ensures.appended (Some h) ok),
            (λ j lt. grind only ({lists}, known.finish.ensures.frame.3.1 j (grind only (lt, {lists})))),
            (known.finish.ensures.unnamed-5 h ok).1))"""

        def finish(extra):
            return f"""({items}, known.match-found.value-field-1,
        grind only (way.value-field-0-is{read}{extra}), way.value-field-1-is, {case}, {kept})"""
        exits[path] = f"""inr (elim known.match-found.branch [
      | inl way ↦ inr (way.in-Some.field-0, grind only (known.in_ok-found.is, way.in-Some.is), {finish("")})
      | inr way ↦ inl (grind only (known.in_ok-found.is, way.in-None.is), {finish(", way.new.ensures.value")})
    ])"""
    evidence = {"-in_err-budget": "(λ deep. absurd (grind default_tactic))"}
    for suffix, term in exits.items():
        evidence[suffix] = f"(λ _. (known.in_ok-budget.field-0, grind default_tactic, {child.format('keywords', term)}))"
    branches = tuple(key for key in evidence if key)
    paths(target, "parser/statement", "parse_file", signature, "BatchFile", "File", "batch_file_model",
          branches, args, recursive=True, label="keywords", evidence=evidence)
    action = native_choices.descending({k: child.format("action", term) for k, term in exits.items()})
    paths(target, "parser/statement", "parse_file", signature, "StreamFile", "File", "stream_file",
          branches, args, recursive=True, label="action", evidence=action)
    lib = target / "proofs/Lib.antt"
    anchor = "from Rattle.seedbed_python.specs.BatchFile use batch_file_model"
    lib.write_text(link.replace_once(lib.read_text(), anchor, anchor + ", finish_flat"))


def pass_tree(target, paths, signature, args):
    child = """(λ _. (known.in_ok-budget.field-0, grind default_tactic,
    known.borrow-parse_statements.new, known.parse_statements-found.result,
    known.parse_statements-found.ensures.line, λ t found eof nodes lists. {}))"""
    match = """elim known.match-found.branch [
      | inl way ↦ {}
      | inr way ↦ absurd (grind only (found, known.in_ok-found.is, way.in-None.is))
    ]"""
    hit = "found, known.in_ok-found.is, way.in-Some.is, way.value-field-1-is"
    first = f"""{hit}, way.value-field-0-is, known.deref.ensures.value,
          nodes, lists, known.add_list-body.ensures.unnamed-2"""
    second = f"""{first}, known.in_ok-body.is,
          known.new-2.ensures.value, known.deref-2.ensures.value, known.add_list-type_ignores.ensures.unnamed-2"""
    both = f"{second}, known.in_ok-type_ignores.is"
    finish = f"""built known.args.state.new known.args.pos _ t known.in_ok-body.field-0
        known.in_ok-type_ignores.field-0 known.finish.ensures.found
        (λ e err. absurd (grind only ({both}, known.finish.ensures.space e err)))
        (λ h ok. let keep = known.finish.ensures.frame.3.1 0 (grind only ({both})) in
          grind only ({both}, keep, known.finish.ensures.lists, known.finish.ensures.appended (Some h) ok,
            known.finish.ensures.unnamed-5 h ok))"""
    evidence = {
        "-in_err-budget": "(λ deep. absurd (grind default_tactic))",
        "-in_err-found": child.format("absurd (grind only (found, known.in_err-found.is))"),
        "": child.format(match.format(finish)),
    }
    for branch, facts in (
        ("-then-not-at", f"{hit}, eof, known.at.ensures.value, known.if-not-at.is"),
        ("-in_err-body", f"{first}, known.in_err-body.is"),
        ("-in_err-type_ignores", f"{second}, known.in_err-type_ignores.is"),
    ):
        evidence[branch] = child.format(match.format(f"absurd (grind only ({facts}))"))
    paths(target, "parser/statement", "parse_file", signature, "PassTree", "Tree", "pass_tree_model",
          tuple(key for key in evidence if key), args, recursive=True, label="tree", evidence=evidence)
    lib = target / "proofs/Lib.antt"
    anchor = "from Rattle.seedbed_python.specs.PassTree use pass_tree_model"
    lib.write_text(link.replace_once(lib.read_text(), anchor, anchor + ", built"))


def outcomes(run, rejected):
    return {
        "-in_err-state": rejected,
        "-in_err-found": run + " (grind only known.in_err-found.is)",
        "-in_err-refusal": run + " (grind only (known.in_ok-found.is, known.in-None.is))",
        "": run + """
    (elim known.match-found.branch [
      | inl way ↦ grind only (known.in_ok-found.is, way.in-Some.is, way.value-is)
      | inr way ↦ grind only (known.in_ok-found.is, way.in-None.is)
    ])""",
    }


def pass_parse(target, paths):
    start = "known.start_parser-state.result known.start_parser-state.ensures.model"
    run = """known.in_ok-state.field-0, known.borrow-parse_file.new, known.parse_file-found.result,
    known.in_ok-state.is, grind only (known.start_parser-state.ensures.unnamed-2, known.in_ok-state.is),
    known.parse_file-found.ensures.line, known.parse_file-found.ensures.tree,"""
    rejected = "absurd (grind only (ready, known.start_parser-state.ensures.unnamed-2, known.in_err-state.is))"
    evidence = {key: f"{start} (λ ready. ({value}))" for key, value in outcomes(run, rejected).items()}
    paths(target, "parser", "parse", "pub fn parse(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError>",
          "PassParse", "Parse", "parse_pass", tuple(key for key in evidence if key), ("source.now", "tokens.now"),
          label="line", evidence=evidence)


def batch_parse(target, paths):
    offset = """(known.match-found.consumed, known.start_offset.result, way.consumed-is,
          known.start_offset.ensures.model, refl)"""
    results = {
        "-in_err-found": "(inl (known.in_err-found.field-0, known.in_err-found.is, refl, refl))",
        "": f"""(inr (elim known.match-found.branch [
      | inl way ↦ inr (way.in-Some.field-0, grind only (known.in_ok-found.is, way.in-Some.is), {offset})
      | inr way ↦ inl (grind only (known.in_ok-found.is, way.in-None.is), {offset})
    ]))""",
    }
    for module, label, file_proof, retry_label, retry_proof in (
        ("BatchParse", "keywords", "parse_batches", "model", "refusal_model"),
        ("StreamFile", "action", "parse_stream", "action", "stream_refusal"),
    ):
        paths(target, "parser", "refusal",
              "fn refusal(source: &[u8], state: &mut Parser) -> Result<ParseError, ParseError>",
              module, "Refuse", retry_proof, ("-in_err-found",), ("source.now", "state.old", "state.new"),
              witnesses=("borrow-parse_statements.new", "parse_statements-found.result",
                         "parse_statements-found.ensures." + label, "end-state"),
              recursive=True, evidence=results, label=retry_label)
        frame = "known.parse_file-found.ensures.frame.0, " if label == "keywords" else ""
        run = f"""(inr (known.in_ok-state.field-0, known.borrow-parse_file.new, known.parse_file-found.result,
    known.in_ok-state.is, grind only (known.start_parser-state.ensures.unnamed-2, known.in_ok-state.is),
    known.parse_file-found.ensures.{label}, {frame}{{}}))"""
        file_error = "grind only known.in_err-found.is"
        missing = "grind only (known.in_ok-found.is, known.in-None.is)"
        failure = f"""known.borrow-refusal.new, known.refusal.result, known.refusal.ensures.{retry_label},
        grind only known.in_err-refusal.is"""
        success = f"""elim known.match-found.branch [
      | inl way ↦ (grind only (known.in_ok-found.is, way.in-Some.is, way.value-is),
          λ bad. absurd (grind only (bad, known.in_ok-found.is, way.in-Some.is)))
      | inr way ↦ (grind only (known.in_ok-found.is, way.in-None.is),
          λ _. (way.borrow-refusal.new, way.refusal.result, way.refusal.ensures.{retry_label},
            grind only (way.in_ok-refusal.is, way.value-is)))
    ]"""
        evidence = {
            "-in_err-state": "(inl (known.in_err-state.field-0, known.in_err-state.is, refl))",
            "-in_err-found": run.format(f"({file_error}, λ bad. absurd (grind only (bad, known.in_err-found.is)))"),
            "-in_err-refusal": run.format(f"({missing}, λ _. ({failure}))"),
            "": run.format(success),
        }
        paths(target, "parser", "parse", "pub fn parse(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError>",
              module, "Parse", file_proof, tuple(key for key in evidence if key), ("source.now", "tokens.now"),
              label=label, evidence=evidence, witnesses=("start_parser-state.result", "start_parser-state.ensures.model"))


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
    proofs = outcomes(run, f"rejected {args} known.in_err-state.field-0 {start} known.in_err-state.is refl")
    for branch, proof in proofs.items():
        goal = f"parser-parse-returns{branch}-clause-empty"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)
