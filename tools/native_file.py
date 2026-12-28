import link_rattle as link
import native_choices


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


def parse_file(target, paths, signature, args):
    child = """known.borrow-parse_statements.new, known.parse_statements-found.result,
    known.parse_statements-found.ensures.action, {}"""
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

        def finish(extra):
            return f"""({items}, known.match-found.value-field-1,
        grind only (way.value-field-0-is{read}{extra}), way.value-field-1-is, {case})"""
        exits[path] = f"""inr (elim known.match-found.branch [
      | inl way ↦ inr (way.in-Some.field-0, grind only (known.in_ok-found.is, way.in-Some.is), {finish("")})
      | inr way ↦ inl (grind only (known.in_ok-found.is, way.in-None.is), {finish(", way.new.ensures.value")})
    ])"""
    action = native_choices.descending({k: child.format(term) for k, term in exits.items()})
    paths(target, "parser/statement", "parse_file", signature, "StreamFile", "File", "stream_file",
          tuple(key for key in action if key), args, recursive=True, label="action", evidence=action)


def parse(target, paths):
    offset = """(known.match-found.consumed, known.start_offset.result, way.consumed-is,
          known.start_offset.ensures.model, refl)"""
    results = {
        "-in_err-found": "(inl (known.in_err-found.field-0, known.in_err-found.is, refl, refl))",
        "": f"""(inr (elim known.match-found.branch [
      | inl way ↦ inr (way.in-Some.field-0, grind only (known.in_ok-found.is, way.in-Some.is), {offset})
      | inr way ↦ inl (grind only (known.in_ok-found.is, way.in-None.is), {offset})
    ]))""",
    }
    paths(target, "parser", "refusal",
          "fn refusal(source: &[u8], state: &mut Parser) -> Result<ParseError, ParseError>",
          "StreamFile", "Refuse", "stream_refusal", ("-in_err-found",), ("source.now", "state.old", "state.new"),
          witnesses=("borrow-parse_statements.new", "parse_statements-found.result",
                     "parse_statements-found.ensures.action", "end-state"),
          recursive=True, evidence=results, label="action")
    args = ("source.now", "tokens.now")
    tracked(target, paths, "parse_tracked", "start_parser", args,
            "pub(crate) fn parse_tracked(source: &[u8], tokens: &[Token]) -> Result<(Tree, bool), ParseError>")
    tracked(target, paths, "parse_owned", "start_owned", ("source.now", "tokens"), """pub(crate) fn parse_owned(
    source: &[u8],
    tokens: Vec<Token>,
    buffers: &mut ParseBuffers,
) -> Result<(Tree, bool), ParseError>""")
    marks = ("subst (WholeMarks known.args.source.now known.args.tokens.now) known.in_{}-tree.is"
             " known.parse_tracked-tree.ensures.whole")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(
        lib.read_text(), needs, "from Rattle.seedbed_python.specs.WholeFile use Marks as WholeMarks\n" + needs))
    paths(target, "parser", "parse",
          "pub fn parse(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError>",
          "WholeFile", "Parse", "parse_whole", ("-in_err-tree",), args, label="whole", evidence={
              "-in_err-tree": f"(inl (known.in_err-tree.field-0, {marks.format('err')}, refl))",
              "": f"(inr (known.in_ok-tree.field-0, {marks.format('ok')}, grind default_tactic))"})


def tracked(target, paths, name, setup, args, signature):
    run = f"""(inr (known.in_ok-state.field-0, known.borrow-parse_file.new, known.parse_file-found.result,
    known.in_ok-state.is, grind only (known.{setup}-state.ensures.unnamed-2, known.in_ok-state.is),
    known.parse_file-found.ensures.action, known.parse_file-found.ensures.frame.0, {{}}))"""
    file_error = "grind only known.in_err-found.is"
    missing = "grind only (known.in_ok-found.is, known.in-None.is)"
    failure = """known.borrow-refusal.new, known.refusal.result, known.refusal.ensures.action,
        grind only known.in_err-refusal.is"""
    success = """elim known.match-found.branch [
      | inl way ↦ (grind only (known.in_ok-found.is, way.in-Some.is, way.value-is),
          λ bad. absurd (grind only (bad, known.in_ok-found.is, way.in-Some.is)))
      | inr way ↦ (grind only (known.in_ok-found.is, way.in-None.is),
          λ _. (way.borrow-refusal.new, way.refusal.result, way.refusal.ensures.action,
            grind only (way.in_ok-refusal.is, way.value-is)))
    ]"""
    evidence = {
        "-in_err-state": "(inl (known.in_err-state.field-0, known.in_err-state.is, refl))",
        "-in_err-found": run.format(f"({file_error}, λ bad. absurd (grind only (bad, known.in_err-found.is)))"),
        "-in_err-refusal": run.format(f"({missing}, λ _. ({failure}))"),
        "": run.format(success),
    }
    branches = tuple(key for key in evidence if key)
    paths(target, "parser", name, signature, "StreamFile", "Parse", "parse_stream", branches, args,
          label="action", evidence=evidence, witnesses=(f"{setup}-state.result", f"{setup}-state.ensures.model"))
    paths(target, "parser", name, signature, "WholeFile", "Marks", "marks_whole", branches, args,
          label="whole", evidence={branch: f"(parser-{name}-returns{branch}-clause-action known)"
                                   for branch in (*branches, "")})
