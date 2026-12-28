import link_rattle as link
from native_check import loop_steps


SOURCE = "known.args.source.now"
START = "known.args.state.old"
END = "known.args.state.new"
STATE = "known.loop-state.state"
INVARIANT = "known.loop-state.invariant.0"
INSIDE = f"{INVARIANT}.2"
BYTE = "known.element-source.value"
FOUND = "known.element-source.is"
MORE = "(grind only (known.loop-state-test.is, known.len.ensures.value))"
ROOM = f"(grind only (known.loop-state-test.is, known.len.ensures.value, {INSIDE}.2))"
STEP = f"{SOURCE} {START} {STATE}"


def track_loop(target, name, begin, advance):
    """Extend the bounds and encoding proof while retaining the native token history."""
    mode = {"tokenize": "false", "tokenize_batched": "true"}[name]
    bound = "now.state.levels ≤ length now.state.outer_indents"
    mark = f") × Active {mode} now.source.now now.state;"
    path = target / "proofs/Invariants.antt"
    text = link.replace_once(path.read_text(), bound + mark, f"{bound} × Track now.source.now now.state{mark}")
    path.write_text(text)
    lib = target / "proofs/Lib.antt"
    text = lib.read_text()
    for ending, proof in (("init", begin), ("preserved", advance)):
        start = f"lexer-{name}-loop-state-{ending} known =\n    ("
        text = link.replace_once(text, start + "grind default_tactic, walk.", start + proof + ",\n      walk.")
    lib.write_text(text)


def batch_begin():
    return f"""(grind default_tactic, grind default_tactic,
    batch_lex.batch_begin {SOURCE} {START} known.after-if-at_line_start.state _
        known.requires.0 (grind only (known.ranges.source-length, known.wide_words.address_space))
        (grind default_tactic)
        (elim known.after-if-at_line_start.branch [
          | inl line ↦ inl (grind only (line.if-at_line_start.is, line.if-depth-eq0.is),
              grind only (line.state-is, line.in_ok-lex_line_start.is, line.lex_line_start.ensures.model),
              grind only (line.state-is, line.lex_line_start.ensures.context))
          | inr skip ↦ inr (grind only skip.not-then-at_line_start.branch, grind only skip.state-is)
        ]) (grind only known.after-if-at_line_start.branch) refl)"""


def batch_space():
    return f"""(grind only {INVARIANT}.0, {INVARIANT}.1,
    batch_lex.batch_space {STEP} _ {INSIDE} {MORE}
        (grind only ({FOUND}, known.in_32.is)) refl)"""


def bracket(index, number):
    name = "open" if index < 3 else "close"
    choice = index % 3
    call = name + (f"-in_{number}" if choice else "")
    arm = name + (f"-{choice + 1}" if choice else "")
    facts = f"known.{call}.ensures"
    new = f"known.borrow-{call}.new"
    ok = f"known.in_ok-{arm}.is"
    refused = f"known.in_err-{arm}"
    byte = f"known.in_{number}.is"

    def token(state, result, path):
        pair = f"({byte}, grind only ({facts}.model, {path}))"
        if index < 5:
            pair = f"inl {pair}"
        case = "inr (" * index + pair + ")" * index
        return f"""(batch_tokens.batch_bracket {SOURCE} {STATE} {state} {result} {BYTE}
            {MORE} {FOUND} {ROOM} {INSIDE}.0
            ({case}))"""

    fits = f"(grind only ({INVARIANT}.1, {facts}.frame))"
    moved = f"(grind only ({facts}.position, {ok}))"
    passed = f"""(grind only ({INVARIANT}.0, {facts}.position, {ok}), {fits},
    batch_lex.batch_more {STEP} {new} {BYTE} {INSIDE}
        {MORE} {FOUND} (grind only {byte})
        {token(new, "(Ok tt)", ok)}
        {fits} {moved}
        (grind only ({facts}.effect, {ok}, {INSIDE}.0))
        (grind only ({facts}.effect, {ok}, {INSIDE}.1)))"""
    err = f"(Err {refused}.field-0)"
    failed = f"""batch_lex.batch_token {STEP} {END} {err} {BYTE} {INSIDE}
        {MORE} {FOUND} (grind only {byte})
        {token(END, err, f"{refused}.is, known.end-state")}
        (grind only ({INVARIANT}.1, {facts}.frame, known.end-state))
        (λ ok. absurd (grind only ok))"""
    return passed, f"-in_err-{arm}", failed


def written():
    quote = """grind only (name.value-field-1-is, name.byte_at.ensures.value,
                name.is_quote.ensures.value, name.if-is_quote.is)"""
    return f"""elim known.after-match-byte.branch [
      | inl comma ↦ inr (inl (comma.in_44.is, comma.value-field-0-is, comma.value-field-1-is))
      | inr rest ↦ elim rest [
        | inl name ↦ inl (grind only name.after-if-byte-ge97.branch,
            grind only (name.scan_name-end.ensures.value.0, name.value-field-1-is),
            grind only (name.scan_name-end.ensures.value, name.value-field-1-is,
                known.loop-state-test.is, known.len.ensures.value),
            grind only (name.scan_name-end.ensures.model, name.value-field-1-is),
            {quote}, {quote},
            grind only (name.keyword.ensures.model, name.value-field-0-is, name.value-field-1-is))
        | inr marks ↦ elim marks [
          | inl dot ↦ inr (inr (inl (dot.if-byte-eq46.is, dot.value-field-0-is, dot.value-field-1-is,
              grind only (dot.value-field-1-is, dot.is_digit.ensures.value, dot.if-not-is_digit.is,
                  dot.byte_at-then-byte-eq46.ensures.value),
              grind only (dot.value-field-1-is, dot.byte_at-then-not-is_digit.ensures.value, dot.if-byte_at-ne46.is))))
          | inr pair ↦ elim pair [
            | inl equal ↦ inr (inr (inr (inl (equal.if-byte-eq61.is, equal.value-field-0-is, equal.value-field-1-is,
                grind only (equal.value-field-1-is, equal.byte_at-then-byte-eq61.ensures.value, equal.if-byte_at-ne61.is)))))
            | inr colon ↦ inr (inr (inr (inr (colon.if-byte-eq58.is, colon.value-field-0-is, colon.value-field-1-is,
                grind only (colon.value-field-1-is, colon.byte_at-then-byte-eq58.ensures.value,
                    colon.if-byte_at-ne61-then-byte-eq58.is)))))
          ]
        ]
      ]
    ]"""


def batch_emit():
    new = "known.borrow-emit.new"
    kind = "known.after-match-byte.value-field-0"
    end = "known.after-match-byte.value-field-1"
    output = f"{BYTE} {kind} {end}"
    args = f"{SOURCE} {STATE}.pos {output}"
    frame = "known.emit.ensures.value"
    fits = f"(grind only ({INVARIANT}.1, {frame}))"
    return f"""let written : batch_tokens.Written {args} = {written()} in
    let token = batch_tokens.written_byte {args} written in
    (grind only ({INVARIANT}.0, token.1, {frame}), {fits},
     batch_lex.batch_more {STEP} {new} {BYTE} {INSIDE}
        {MORE} {FOUND} token.0
        (batch_tokens.batch_emit {SOURCE} {STATE} {new} {output}
            {MORE} {FOUND} {ROOM} {INSIDE}.0
            known.emit.ensures.model (grind only {frame}) written)
        {fits} (grind only ({frame}, token.1))
        (grind only ({frame}, {INSIDE}.0)) (grind only ({frame}, {INSIDE}.1)))"""


def fallback(call, gap):
    facts = f"known.{call}.ensures"
    return f"""batch_lex.batch_token {STEP} {END} known.{call}.result {BYTE}
        {INSIDE} {MORE} {FOUND}
        (grind only {gap}) {facts}.model
        (grind only ({INVARIANT}.1, {facts}.frame)) {facts}.progress"""


def batch_step(target, paths):
    returns = {
        "-then-context_levels-ne0": f"""batch_lex.batch_plain {SOURCE} {START} {END}
        known.lex_step.result known.requires.0 known.lex_step.ensures.model
        known.lex_step.ensures.levels known.lex_step.ensures.progress""",
        "-in_err-lex_line_start": f"""batch_lex.batch_line_error {SOURCE} {START} {END}
        known.in_err-lex_line_start.field-0 known.requires.0
        (grind only (known.requires.0, known.ranges.source-length, known.wide_words.address_space))
        (grind default_tactic) (grind default_tactic)
        (grind only (known.lex_line_start.ensures.model, known.in_err-lex_line_start.is, known.end-state))""",
        "-in_10": f"""batch_lex.batch_token {STEP} {END} (Ok tt) {BYTE} {INSIDE}
        {MORE} {FOUND} (grind only known.in_10.is)
        (batch_tokens.batch_line {SOURCE} {STATE} {END} (Ok tt) {BYTE}
            {MORE} {FOUND} (grind only known.in_10.is, refl, known.lex_newline.ensures.model))
        (grind only ({INVARIANT}.1, known.lex_newline.ensures.frame))
        (λ _. known.lex_newline.ensures.progress.0)""",
        "-then-is_quote": fallback("lex_token", "known.after-if-byte-ge97.branch"),
        "-in_9": f"""batch_lex.batch_code {STEP} {END} known.lex_code.result
        {INSIDE} {MORE} known.lex_code.ensures.model
        known.lex_code.ensures.levels known.lex_code.ensures.progress""",
        "-else-byte-eq58": fallback("lex_token-else-byte-eq58", "(known.in_default.is, known.in_default-byte.is)"),
        "": f"""batch_lex.batch_end {SOURCE} {START} {END}
        (subst (batch_lex.Inside {SOURCE} {START}) (batch_sym known.end-state) {INSIDE})
        (grind only (known.loop-state-test.is, known.len.ensures.value, known.end-state))
        (grind only ({INVARIANT}.1, known.end-state))""",
    }
    steps = [("loop-state-init", batch_begin()), ("loop-state-preserved", batch_space())]
    for index, number in enumerate((40, 91, 123, 41, 93, 125)):
        passed, suffix, failed = bracket(index, number)
        steps.append((f"loop-state-preserved-{index + 2}", passed))
        returns[suffix] = failed
    steps.append(("loop-state-preserved-8", batch_emit()))
    levels = "now.state.old.levels ≤ length now.state.old.outer_indents"
    inside = "BatchInside now.source.now now.args.state.old now.state.old"
    loop_steps(target, "batch_step", (levels + ")", f"{levels} ×\n      {inside})"),
               ("from Rattle.seedbed_python.specs.BatchLex use Inside as BatchInside",
                "use Rattle.seedbed_python.specs.BatchLex as batch_lex",
                "use Rattle.seedbed_python.specs.BatchTokens as batch_tokens",
                "from std.Path use sym as batch_sym"), (), prefix="lexer")
    lib = target / "proofs/Lib.antt"
    text = lib.read_text()
    for goal, proof in steps:
        start = f"lexer-batch_step-{goal} known =\n    ("
        text = link.replace_once(text, start + "grind default_tactic,", start + proof + ",")
    lib.write_text(text)
    paths(target, "lexer", "batch_step", "fn batch_step(source: &[u8], state: &mut Lexer) -> Result<(), LexError>",
          "BatchLex", "Batch", None, tuple(k for k in returns if k),
          ("source.now", "state.old", "state.new"), evidence=returns)


def tokenize_batched(target, paths):
    begin = """enter_loop known.args.source.now known.in_ok-state.field-0
        known.check_text-checked.result known.start_state-state.result
        known.check_text-checked.ensures.model known.start_state-state.ensures.model
        (grind only known.in_ok-checked.is) (grind only known.in_ok-state.is)
        (grind only (known.check_text-checked.ensures.value, known.in_ok-checked.is))
        (grind only (known.start_state-state.ensures.value, known.in_ok-state.is))"""
    next_state = f"{SOURCE} {STATE} known.borrow-batch_step.new"
    passed = f"""batch_lex.advance {next_state} {INVARIANT}
        (subst (batch_lex.Batch {next_state}) known.in_ok-batch_step.is known.batch_step.ensures.model)"""
    track_loop(target, "tokenize_batched", begin, passed)
    returns = {
        "-in_err-checked": """verified_tokens _ _ (text_failure known.args.source.now known.in_err-checked.field-0
            known.check_text-checked.result known.check_text-checked.ensures.model (grind only known.in_err-checked.is))
        (λ accepted. absurd (grind only (known.check_text-checked.ensures.value.0, known.in_err-checked.is, accepted.0)))""",
        "-in_err-state": """verified_tokens _ _ (start_failure known.args.source.now known.in_err-state.field-0
            known.check_text-checked.result known.start_state-state.result
            known.check_text-checked.ensures.model known.start_state-state.ensures.model
            (grind only known.in_ok-checked.is) (grind only known.in_err-state.is))
        (encoding_failure known.args.source.now known.in_err-state.field-0
            (grind only (known.start_state-state.ensures.value, known.in_err-state.is)))""",
        "-in_err-batch_step": f"""batch_lex.failed {next_state} known.in_err-batch_step.field-0 {INVARIANT}
        (subst (batch_lex.Batch {next_state}) known.in_err-batch_step.is known.batch_step.ensures.model)""",
        "": f"finished {SOURCE} {STATE} _ {INVARIANT} known.finish.ensures.model (grind default_tactic)",
    }
    evidence = {key: f"""public_tokens {SOURCE} _ known.ranges.source-items
    (grind only (known.ranges.source-length, known.wide_words.address_space))
    ({proof})""" for key, proof in returns.items()}
    paths(target, "lexer", "tokenize_batched", "pub fn tokenize_batched(source: &[u8]) -> Result<Vec<Token>, LexError>",
          "Whole", "Public", None, tuple(k for k in returns if k), ("source.now",),
          evidence=evidence, label="startup_model")


def attach(target, paths):
    batch_step(target, paths)
    tokenize_batched(target, paths)
