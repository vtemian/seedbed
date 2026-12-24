import link_rattle as link


SPECIAL = ("String", "FstringStart", "FstringMiddle", "FstringEnd", "TstringStart", "TstringMiddle",
           "TstringEnd", "Number", "Exclamation")


def quiet_table(labels):
    missing = set(SPECIAL) - labels.keys()
    if missing:
        raise ValueError(f"unknown checked tokens {sorted(missing)}")
    lines = ["""from ml.Base.Data use false
from ml.SeedbedPython.FunsPart001 use closed-4008483fc0ee as first
from ml.SeedbedPython.FunsPart023 use needs-check
use ml.SeedbedPython.Types as model
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Lookahead use done
from Rattle.seedbed_python.specs.Quiet use Plain
from std.Path use refl, ◌≡◌

abbrev pub run : model.seedbed_python-check-Run
run = record { open' = false; bytes = false }

abbrev pub bang : model.seedbed_python-check-Bang
bang = record { waiting = false; stop = first }

pub cold : (k : model.TokenKind) → Plain (project.token-TokenKind k) → needs-check k run bang ≡ done false"""]
    for name, tag in labels.items():
        proof = f"absurd (h.{SPECIAL.index(name)} refl)" if name in SPECIAL else "refl"
        lines.append(f"cold model.{tag} h = {proof}")
    return "\n".join(lines) + "\n"


def attach(target, paths):
    source = target / "src/check.rt"
    text = source.read_text()
    anchor = "ghost { use Rattle.seedbed_python.specs.IntDigits as digits };"
    text = link.replace_once(text, anchor, anchor + "\nghost { use Rattle.seedbed_python.specs.Quiet as quiet };")
    stream = "quiet.Quiet tokens.now → result ≡ Ok tt"
    tree = "quiet.Flat arena.now → result ≡ Ok tt"
    clauses = {
        "needs_check": "quiet.Plain kind → run.open ≡ false → run.bytes ≡ false → bang.waiting ≡ false → result ≡ false",
        "check_stream": stream,
        "check_tokens": stream,
        "stmt_view_of": "quiet.Direct stmt.now → quiet.Clear result",
        "stmt_view": "quiet.Flat arena.now → quiet.Clear result",
        "future_import_step": "quiet.Flat arena.now → result ≡ Ok false",
        "scan_future_imports": tree,
        "check_future_imports": tree,
        "has_pattern": "quiet.Flat arena.now → result ≡ false",
        "check_complex_parts": tree,
        "check": "quiet.Quiet tokens.now → " + tree,
    }
    for name, clause in clauses.items():
        start = text.index(f"fn {name}(")
        end = text.index("{\n    ", start)
        head = text[start:end]
        text = link.replace_once(text, head, head.rstrip() + "\n    ensures quiet { " + clause + " }\n")
    source.write_text(text)

    proof = target / "proofs/Invariants.antt"
    text = link.replace_once(proof.read_text(), "from std.Bool use cond",
                             "from std.Bool use cond, false\nfrom Rattle.seedbed_python.specs.Quiet use Quiet")
    before = "× now.nest.depth ≤ now.index;"
    after = """× now.nest.depth ≤ now.index ×
      (Quiet now.tokens.now → (now.run.open ≡ false) ×
          (now.run.bytes ≡ false) × (now.bang.waiting ≡ false));"""
    proof.write_text(link.replace_once(text, before, after))
    paths(target, "check", "check_tokens",
          "fn check_tokens(source: &[u8], tokens: &[Token]) -> Result<(), ParseError>",
          "QuietTokens", "Check", "token_check_model",
          ("-in-Ok", "-in_err-check_conversions", "-in_err-check_escapes", "-in_err-check_mixed_bytes"))
    paths(target, "check", "check_future_imports",
          "fn check_future_imports(source: &[u8], arena: &Tree) -> Result<(), ParseError>",
          "QuietFuture", "Check", "future_check_model", (), ("arena.now",))
    paths(target, "check", "check_complex_parts",
          "fn check_complex_parts(source: &[u8], arena: &Tree) -> Result<(), ParseError>",
          "QuietParts", "Check", "parts_check_model", ("-then-not-has_pattern", "-then-root-len"), ("arena.now",))
    paths(target, "check", "check",
          "pub fn check(source: &[u8], tokens: &[Token], arena: &Tree) -> Result<(), ParseError>",
          "CheckPass", "Check", "check_model", ("-in_err-check_tokens", "-in_err-check_future_imports"),
          ("tokens.now", "arena.now"))


def string_flags(target, paths):
    module = "Rattle.seedbed_python.specs.PrefixFlags"
    invariant = target / "proofs/Invariants.antt"
    text = invariant.read_text()
    start = text.index("check-string_prefix = record {")
    end = text.index("\n}", start)
    body = text[start:end]
    new = link.replace_once(body, "loop-pos = λ _. Unit {0};", """loop-pos = λ now.
      WalkFlags now.source.now now.args.start now.args.end now.pos now.raw now.bytes;""")
    invariant.write_text(f"from {module} use Walk as WalkFlags\n" + text[:start] + new + text[end:])
    step = """known.loop-pos.pos known.loop-pos.raw known.loop-pos.bytes known.pos.result known.byte_at.result
        known.after-if-letter-eq114.raw known.after-if-letter-eq98.bytes known.loop-pos.invariant
        (grind default_tactic, known.byte_at.ensures.model,
            subst (FlagQuote known.byte_at.result) (grind default_tactic) known.is_quote.ensures.model)
        (grind default_tactic) (grind default_tactic) (grind default_tactic) (grind default_tactic)"""
    inputs = "known.args.source.now known.args.start known.args.end"
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use flags_begin, flags_more\n"
                             "from Rattle.seedbed_python.specs.ByteTests use Quote as FlagQuote\n" + needs)
    for ending, proof in (("init", f"flags_begin {inputs}"), ("preserved", f"flags_more {inputs} {step}")):
        goal = f"check-string_prefix-loop-pos-{ending}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"\npub {goal} {{𝓁}} : {goal}-goal {{𝓁}}\n{goal} known = {proof}\n"
    lib.write_text(text)
    paths(target, "check", "string_prefix", "fn string_prefix(source: &[u8], start: usize, end: usize) -> Prefix",
          "PrefixFlags", "Flags", "flags_end", (), ("source.now", "start", "end"),
          witnesses=("loop-pos.invariant",))


def mixed_step(target, paths):
    marked = """(inr (grind default_tactic, known.is_bytes_literal-bytes.result,
        known.is_bytes_literal-bytes.ensures.model, grind default_tactic))"""
    for name, model in (("is_string_start", "Opens"), ("is_string_end", "Closes")):
        paths(target, "check", name, f"fn {name}(kind: TokenKind) -> bool", "MixedStep", model,
              f"{model.lower()}_model", (), ("kind",))
    paths(target, "check", "is_bytes_literal", "fn is_bytes_literal(source: &[u8], tok: Token) -> bool",
          "MixedStep", "Literal", "literal_model", (), ("source.now", "tok"))
    paths(target, "check", "mixed_step",
          "fn mixed_step(source: &[u8], tok: Token, run: Run) -> Result<Run, ParseError>",
          "MixedStep", "Mixed", "mixed_model", ("-then-not-is_significant", "-then-bytes-bytes"),
          ("source.now", "tok", "run"), evidence={
              "-then-not-is_significant": "(inl (grind default_tactic, refl))",
              "-then-bytes-bytes": marked, "": marked,
          })


def conversion_step(target, paths):
    waited = """(inr (grind default_tactic, inl (grind default_tactic, known.conversion_follows.result,
        known.conversion_follows.ensures.model, grind default_tactic)))"""
    started = "(inr (grind default_tactic, inr (grind default_tactic, grind default_tactic)))"
    paths(target, "check", "conversion_name_ok", "fn conversion_name_ok(source: &[u8], tok: Token) -> bool",
          "ConversionStep", "Name", "accepted_model", ("-then-not-all_ascii",), ("source.now", "tok"))
    paths(target, "check", "conversion_follows",
          "fn conversion_follows(source: &[u8], tok: Token, bang: Bang) -> bool",
          "ConversionStep", "Follows", "conversion_follow_model", (), ("source.now", "tok", "bang"))
    paths(target, "check", "conversion_step",
          "fn conversion_step(source: &[u8], tok: Token, bang: Bang) -> Result<Bang, ParseError>",
          "ConversionStep", "Converted", "converted_model",
          ("-then-not-is_significant", "-then-not-conversion_follows", "-then-waiting", "-then-eq"),
          ("source.now", "tok", "bang"), evidence={
              "-then-not-is_significant": "(inl (grind default_tactic, refl))",
              "-then-not-conversion_follows": waited, "-then-waiting": waited, "-then-eq": started, "": started,
          })


def token_loops(target, paths):
    for name, module, word, state, step, ending in (
        ("check_mixed_bytes", "MixedLoop", "mixed", "run", "mixed_step", ()),
        ("check_conversions", "ConversionLoop", "conversion", "bang", "conversion_step", ("-then-waiting",)),
    ):
        token_loop(target, paths, name, module, word, state, step, ending)


def token_loop(target, paths, name, module, word, state, step, ending):
    home = f"Rattle.seedbed_python.specs.{module}"
    walk = f"Walk{word.title()}"
    invariant = target / "proofs/Invariants.antt"
    text = invariant.read_text()
    start = text.index(f"check-{name} = record {{")
    end = text.index("\n}", start)
    body = link.replace_once(text[start:end], "loop-index = λ _. Unit {0};",
                             f"loop-index = λ now. {walk} now.source.now now.tokens.now now.index now.{state};")
    invariant.write_text(f"from {home} use Walk as {walk}\n" + text[:start] + body + text[end:])
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {home} use begin_{word}, more_{word}\n{needs}")
    inputs = "known.args.source.now known.args.tokens.now"
    current = f"known.loop-index.index known.loop-index.{state}"
    more = f"""more_{word} {inputs} {current} known.index.result known.in_ok-{state}.field-0 known.loop-index.invariant
        (known.element-tokens.value, grind default_tactic, known.element-tokens.is, grind default_tactic) known.index.is"""
    for part, proof in (("init", f"begin_{word} {inputs}"), ("preserved", more)):
        goal = f"check-{name}-loop-index-{part}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"\npub {goal} {{𝓁}} : {goal}-goal {{𝓁}}\n{goal} known = {proof}\n"
    lib.write_text(text)
    stopped = f"-in_err-{state}"
    evidence = {branch: "(inr (grind default_tactic, grind default_tactic))" for branch in (*ending, "")}
    evidence[stopped] = f"""(inl (known.in_err-{state}.field-0,
        (known.element-tokens.value, grind default_tactic, known.element-tokens.is, grind default_tactic), refl))"""
    paths(target, "check", name, f"fn {name}(source: &[u8], tokens: &[Token]) -> Result<(), ParseError>",
          module, "Finished", f"end_{word}", (stopped, *ending), ("source.now", "tokens.now"),
          witnesses=("loop-index.index", f"loop-index.{state}", "loop-index.invariant"), evidence=evidence)


def checked_pass(target, paths):
    parser = "known.parse-arena.result known.parse-arena.ensures.line"
    success = """(λ a ok. (known.check.result,
    subst (λ tree. Check known.args.tokens.now tree known.check.result)
        (grind only (ok, known.in_ok-arena.is)) known.check.ensures.model, λ yes. grind default_tactic))"""
    evidence = {
        "-in_err-arena": parser + " (λ a ok. absurd (grind only (ok, known.in_err-arena.is)))",
        "-in_err-check": f"{parser} {success}",
        "": f"{parser} {success}",
    }
    signature = "pub fn parse_checked(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError>"
    paths(target, "check", "parse_checked", signature, "PassParse", "Checked", "checked_pass",
          ("-in_err-arena", "-in_err-check"), ("source.now", "tokens.now"), label="line", evidence=evidence)
    lib = target / "proofs/Lib.antt"
    anchor = "from Rattle.seedbed_python.specs.CheckPass use check_model"
    lib.write_text(link.replace_once(lib.read_text(), anchor, anchor + ", Check"))


def checked_batches(target, paths):
    paths(target, "check", "check",
          "pub fn check(source: &[u8], tokens: &[Token], arena: &Tree) -> Result<(), ParseError>",
          "BatchChecked", "Check", "plain_check", ("-in_err-check_tokens", "-in_err-check_future_imports"),
          ("tokens.now", "arena.now"), label="plain")
    passed = """((λ e err. absurd (grind only (err, known.in_ok-arena.is))), λ a ok.
    (known.check.result, subst (λ tree. BatchCheck known.args.tokens.now tree known.check.result)
        (grind only (ok, known.in_ok-arena.is)) known.check.ensures.plain, λ yes. grind default_tactic))"""
    failed = """((λ e err. grind only (err, known.in_err-arena.is)),
    λ a ok. absurd (grind only (ok, known.in_err-arena.is)))"""
    signature = "pub fn parse_checked(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError>"
    for label, model, proof in (("keywords", "Checked", "checked_batches"),
                                ("action", "CheckedStream", "checked_stream")):
        paths(target, "check", "parse_checked", signature, "BatchChecked", model, proof,
              ("-in_err-arena", "-in_err-check"), ("source.now", "tokens.now"), label=label,
              witnesses=("parse-arena.result", "parse-arena.ensures." + label),
              evidence={"-in_err-arena": failed, "-in_err-check": passed, "": passed})
    lib = target / "proofs/Lib.antt"
    anchor = "from Rattle.seedbed_python.specs.BatchChecked use plain_check"
    lib.write_text(link.replace_once(lib.read_text(), anchor, anchor + ", Check as BatchCheck"))


def checked(target):
    source = target / "src/parser/action.rt"
    text = source.read_text()
    for model in ("Add", "Finish"):
        start = text.index("    ensures model { actions." + model + " ")
        text = text[:start] + """    ensures space {
        (e : types.error-ParseError) → result ≡ Err e → 4294967296 ≤ length state.old.arena.nodes
    }
""" + text[start:]
    source.write_text(text)

    source = target / "src/parser/statement.rt"
    anchor = "    ensures present { file.Marker state.old pos budget → ¬ (result ≡ Ok None) }"
    source.write_text(link.replace_once(source.read_text(), anchor, anchor + """
    ensures singleton {
        file.Marker state.old pos budget → state.old.arena.nodes ≡ [] → state.old.arena.lists ≡ [] →
        (length state.new.arena.nodes ≡ 1) × (state.new.arena.lists ≡ []) ×
            ((e : types.error-ParseError) → result ≡ Err e → ⊥)
    }"""))

    module = "Rattle.seedbed_python.specs.CheckedEmpty"
    for name, anchor, clause in (
        ("parser", "    ensures empty { emptyparse.Empty tokens.now result }", "formed { single.Formed tokens.now result }"),
        ("check", "    ensures model { early.Checked tokens.now result }", "empty { single.Checked tokens.now result }"),
    ):
        source = target / f"src/{name}.rt"
        header = "ghost { use Rattle.seedbed_python.specs.Early as early };"
        text = link.replace_once(source.read_text(), header, f"ghost {{ use {module} as single }};\n{header}")
        source.write_text(link.replace_once(text, anchor, anchor + "\n    ensures " + clause))

    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use no_error as no_parse_error, checked\n{needs}")
    args = "known.args.tokens.now _ known.parse-arena.result"
    formed = "known.parse-arena.ensures.formed"
    run = f"""checked {args} known.in_ok-arena.field-0 known.check.result
    {formed} known.parse-arena.ensures.empty known.in_ok-arena.is known.check.ensures.model.0"""
    proofs = {
        "-in_err-arena": f"no_parse_error {args} known.in_err-arena.field-0 {formed} known.in_err-arena.is",
        "-in_err-check": run + " (grind only known.in_err-check.is)",
        "": run + " (λ _. refl)",
    }
    for branch, proof in proofs.items():
        goal = f"check-parse_checked-returns{branch}-clause-empty"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)
