import re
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


def way_chain(first, count, leaf):
    chain = leaf.format(way="rest" if count > 1 else first)
    for index in reversed(range(count - 1)):
        chain = f"elim {'rest' if index else first} [ inl way ↦ {leaf.format(way='way')} | inr rest ↦ {chain} ]"
    return chain


def other_chain(target, matched, leaf):
    source = (target / "src/token.rt").read_text()
    start = source.index("pub enum TokenKind {")
    kinds = re.findall(r"^    (\w+),$", source[start:source.index("\n}", start)], re.M)
    return way_chain("miss.matches!in_default.is", len(kinds) - matched, leaf)


def other_kind(target):
    other = other_chain(target, 1, "λ i. KindNumber ({way}.is i)")
    return f"""elim known.matches!match-kind.branch [
        inl hit ↦ absurd (grind only (hit.value-is, known.if-not-matches.is)) | inr miss ↦ {other} ]"""


def digit_step(target, paths):
    module = "Rattle.seedbed_python.specs.DigitScan"
    invariant = target / "proofs/Invariants.antt"
    text = link.replace_once(invariant.read_text(), "Prefix now.source.now now.args.start now.pos now.count now.nonzero;",
                             """Prefix now.source.now now.args.start now.pos now.count now.nonzero ×
      WalkDigits now.source.now now.args.start now.args.end now.pos now.count now.nonzero;""")
    invariant.write_text(f"from {module} use Walk as WalkDigits\n{text}")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use digits_begin, digits_more\n{needs}")
    inputs = "known.args.source.now known.args.start known.args.end"
    text = link.replace_once(text, "check-scan_digits-loop-pos-init known = grind",
                             "check-scan_digits-loop-pos-init known = (grind, grind, grind, grind,\n"
                             f"    digits_begin {inputs[:-15]} known.args.end)")
    more = f"""(grind, grind, grind, grind,
    digits_more {inputs} known.loop-pos.pos known.loop-pos.count known.loop-pos.nonzero
        known.pos.result known.if-is_digit.count known.if-is_digit.nonzero known.byte_at-byte.result
        known.is_digit.result known.loop-pos.invariant.4
        (grind default_tactic, known.byte_at-byte.ensures.model, known.is_digit.ensures.model)
        (grind default_tactic) (grind default_tactic) (grind default_tactic))"""
    text = link.replace_once(text, "check-scan_digits-loop-pos-preserved known = grind",
                             f"check-scan_digits-loop-pos-preserved known = {more}")
    lib.write_text(text)
    read = """(inr (known.byte_at-byte.result, (grind default_tactic, known.byte_at-byte.ensures.model,
        subst (DigitRead known.byte_at-byte.result) (grind default_tactic) known.is_digit.ensures.model),
        grind default_tactic, refl))"""
    lib.write_text(link.replace_once(lib.read_text(), needs,
                                     f"from Rattle.seedbed_python.specs.ByteTests use Digit as DigitRead\n"
                                     "from Rattle.seedbed_python.specs.DigitStep use Number as KindNumber\n" + needs))
    paths(target, "check", "scan_digits", "fn scan_digits(source: &[u8], start: usize, end: usize) -> Digits",
          "DigitScan", "Scanned", "digits_end", ("-then-byte-ne95",), ("source.now", "start", "end"),
          witnesses=("loop-pos.pos", "loop-pos.count", "loop-pos.nonzero", "loop-pos.invariant.4"),
          evidence={"-then-byte-ne95": read, "": "(inl (grind default_tactic, grind default_tactic))"})
    weighed = """(inr (grind default_tactic, known.scan_digits.result, known.scan_digits.ensures.model,
        grind default_tactic))"""
    paths(target, "check", "int_digits_step", "fn int_digits_step(source: &[u8], tok: Token) -> Result<(), ParseError>",
          "DigitStep", "Stepped", "stepped_model", ("-then-not-matches",), ("source.now", "tok"),
          evidence={"-then-not-matches": f"(inl ({other_kind(target)}, refl))", "": weighed})


def loop_steps(target, name, invariant, uses, steps):
    path = target / "proofs/Invariants.antt"
    text = path.read_text()
    start = text.index(f"check-{name} = record {{")
    end = text.index("\n}", start)
    old, new = invariant
    path.write_text(f"{uses[0]}\n" + text[:start] + link.replace_once(text[start:end], old, new) + text[end:])
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, "\n".join(uses[1:]) + "\n" + needs)
    for goal, proof in steps:
        goal = f"check-{name}-{goal}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"\npub {goal} {{𝓁}} : {goal}-goal {{𝓁}}\n{goal} known = {proof}\n"
    lib.write_text(text)


def escape_leaves(target, paths):
    paths(target, "check", "byte_plus", "fn byte_plus(source: &[u8], pos: usize, offset: usize) -> u8",
          "RangeTest", "Plus", "plus_model", (), ("source.now", "pos", "offset"))
    paths(target, "check", "unicode_range_ok", "fn unicode_range_ok(source: &[u8], from: usize) -> bool",
          "RangeTest", "Ranged", "unicode_model", (), ("source.now", "from"))
    home = "from Rattle.seedbed_python.specs.HexLoop use"
    inputs = "known.args.source.now known.args.from known.args.end known.args.count"
    letter = "(known.byte_at.ensures.model, subst (HexRead known.byte_at.result) (grind default_tactic)\n" \
             "        known.is_hex_digit.ensures.model)"
    loop_steps(target, "hex_run", ("(0 < now.offset → now.pos ≤ now.args.end);",
                                   "(0 < now.offset → now.pos ≤ now.args.end) ×\n"
                                   "      WalkHex now.source.now now.args.from now.args.end now.args.count now.pos now.offset;"),
               (f"{home} HexWalk as WalkHex", f"{home} hex_begin, hex_more",
                "from Rattle.seedbed_python.specs.ByteResults use Exact-is_hex_digit as HexRead"),
               (("loop-offset-init", "(grind default_tactic, grind default_tactic, grind default_tactic,\n"
                                     f"    hex_begin {inputs})"),
                ("loop-offset-preserved", f"""(grind default_tactic, grind default_tactic, grind default_tactic,
    hex_more {inputs} known.loop-offset.pos known.loop-offset.offset known.pos.result known.offset.result
        known.byte_at.result known.loop-offset.invariant.3 {letter}
        (grind default_tactic) (grind default_tactic) (grind default_tactic) (grind default_tactic)
        known.pos.is known.offset.is)""")))
    paths(target, "check", "hex_run", "fn hex_run(source: &[u8], from: usize, end: usize, count: usize) -> bool",
          "HexLoop", "HexRun", "hex_end", ("-then-not-is_hex_digit",), ("source.now", "from", "end", "count"),
          witnesses=("loop-offset.pos", "loop-offset.offset", "loop-offset.invariant.3"), evidence={
              "-then-not-is_hex_digit": f"""(inr (grind default_tactic, refl, elim known.after-if-pos-end-2.branch [
        | inl way ↦ inl (grind default_tactic)
        | inr way ↦ inr (grind default_tactic, way.byte_at.result, {letter.replace("known.", "way.")}) ]))""",
              "": "(inl (grind default_tactic, refl))",
          })


def escape_cases():
    big = "(grind default_tactic)"

    def letter(case):
        return f"""{big} (inr (grind default_tactic, known.byte_at-letter.result, known.byte_at-letter.ensures.model,
        known.from.result, known.from.is, {case}))"""

    def run(name):
        return f"(grind default_tactic, (known.{name}.result, known.{name}.ensures.model, grind default_tactic, " \
               "grind default_tactic))"

    def plain(case):
        return letter(f"inr (inr (grind default_tactic, grind default_tactic, {case}))")

    whole = "(grind default_tactic, known.{}.ensures.model)"
    return {
        "-then-sub-eq1": f"{big} (inl (grind default_tactic, refl))",
        "-then-letter-eq120": letter(f"inl {run('hex_run')}"),
        "-then-bytes": letter("inr (inl (grind default_tactic, grind default_tactic, refl))"),
        "-then-letter-eq117": plain(f"inl {run('hex_run-then-letter-eq117')}"),
        "-then-letter-eq85": plain(f"inr (inl {whole.format('wide_escape')})"),
        "-then-letter-eq78": plain(f"inr (inr (inl {whole.format('named_escape')}))"),
        "": plain("inr (inr (inr (grind default_tactic, grind default_tactic, grind default_tactic, refl)))"),
    }


def escape_steps(target, paths):
    cases = escape_cases()
    home = "from Rattle.seedbed_python.specs.CloseLoop use"
    inputs = "known.args.source.now (known.args.from + 1) known.args.end"
    loop_steps(target, "named_escape", ("loop-pos = λ _. Unit {0};", """loop-pos = λ now.
      WalkClose now.source.now (now.args.from + 1) now.args.end now.pos;"""),
               (f"from Prim.Native.Nat use ◌+◌\n{home} CloseWalk as WalkClose",
                f"{home} close_begin, close_more, close_end"),
               (("loop-pos-init", f"close_begin {inputs} known.pos.result known.pos.is"),
                ("loop-pos-preserved", f"""close_more {inputs} known.loop-pos.pos known.pos-2.result
    known.byte_at-then-pos-end.result known.loop-pos.invariant (grind default_tactic) (grind default_tactic)
    known.byte_at-then-pos-end.ensures.model (grind default_tactic) (grind default_tactic)""")))
    paths(target, "check", "named_escape", "fn named_escape(source: &[u8], from: usize, end: usize) -> Escape",
          "EscapeStep", "Named", "named_escape_model", ("-then-byte_at-ne123",), ("source.now", "from", "end"), evidence={
              "-then-byte_at-ne123": """(grind default_tactic) (elim known.after-if-from-end-2.branch [
        | inl way ↦ inl (grind default_tactic, refl)
        | inr way ↦ inr (grind default_tactic, way.byte_at.result, way.byte_at.ensures.model,
            inl (grind default_tactic, refl)) ])""",
              "": """(grind default_tactic) (inr (grind default_tactic, known.byte_at.result, known.byte_at.ensures.model,
        inr (grind default_tactic, known.loop-pos.pos,
            close_end known.args.source.now (known.args.from + 1) known.args.end known.loop-pos.pos
                known.loop-pos.invariant (elim known.not-then-pos-end.branch [
                  | inl way ↦ inl (grind default_tactic)
                  | inr way ↦ inr (grind default_tactic, way.byte_at-then-pos-end.result,
                      way.byte_at-then-pos-end.ensures.model, grind default_tactic) ]), grind default_tactic)))""",
          })
    paths(target, "check", "wide_escape", "fn wide_escape(source: &[u8], from: usize, end: usize) -> Escape",
          "EscapeStep", "Wide", "wide_escape_model", (), ("source.now", "from", "end"))
    paths(target, "check", "escape_step", "fn escape_step(source: &[u8], at: usize, end: usize, bytes: bool) -> Escape",
          "EscapeStep", "Step", "escape_step_model", tuple(cases)[:-1], ("source.now", "at", "end", "bytes"), evidence=cases)


def string_scans(target, paths):
    home = "from Rattle.seedbed_python.specs.EscapeScan use"
    inputs = "known.args.source.now known.args.start known.args.end known.args.bytes"
    loop_steps(target, "scan_escapes", ("loop-pos = λ _. Unit {0};", """loop-pos = λ now.
      WalkScan now.source.now now.args.start now.args.end now.args.bytes now.pos;"""),
               (f"{home} Walk as WalkScan", f"{home} slash_begin, slash_more"),
               (("loop-pos-init", f"slash_begin {inputs}"),
                ("loop-pos-preserved", f"""slash_more {inputs} known.loop-pos.pos _ known.loop-pos.invariant
    (grind default_tactic) (grind default_tactic) (known.byte_at.result, known.byte_at.ensures.model,
        elim known.if-byte_at-eq92.branch [
          | inl way ↦ inl (way.if-byte_at-eq92.is, way.escape_step.result, way.escape_step.ensures.model, grind default_tactic)
          | inr way ↦ inr (way.if-byte_at-eq92.is, grind default_tactic) ])""")))
    paths(target, "check", "scan_escapes", "fn scan_escapes(source: &[u8], start: usize, end: usize, bytes: bool) -> Scan",
          "EscapeScan", "Scanned", "slash_end", ("-in-Invalid",), ("source.now", "start", "end", "bytes"),
          witnesses=("loop-pos.pos", "loop-pos.invariant"), evidence={
              "-in-Invalid": """(inr (grind default_tactic, known.byte_at.result, known.byte_at.ensures.model,
        known.if-byte_at-eq92.is, known.escape_step.result, known.escape_step.ensures.model, known.in-Invalid.is, refl))""", "": "(inl (grind default_tactic, refl))"})
    paths(target, "check", "quote_len", "fn quote_len(source: &[u8], quote_at: usize, end: usize) -> usize",
          "StringEscapes", "Quotes", "quotes_model", (), ("source.now", "quote_at", "end"))
    paths(target, "check", "scan_result", "fn scan_result(found: Scan) -> Result<(), ParseError>",
          "StringEscapes", "Result", "scan_result_model", (), ("found",))
    prefix = """(grind default_tactic) (known.string_prefix-prefix.result, known.string_prefix-prefix.ensures.model,
        {})"""
    paths(target, "check", "string_escapes", "fn string_escapes(source: &[u8], tok: Token) -> Result<(), ParseError>",
          "StringEscapes", "Strung", "strung_model", ("-then-raw", "-then-quote_at-end"), ("source.now", "tok"), evidence={
              "-then-raw": prefix.format("inl (known.if-raw.is, refl)"),
              "-then-quote_at-end": prefix.format("inr (inl (known.if-raw.is, known.if-quote_at-end.is, refl))"),
              "": prefix.format("""inr (inr (known.if-raw.is, grind default_tactic,
            known.quote_len-quotes.result, known.quote_len-quotes.ensures.model, known.start.result, known.start.is,
            grind default_tactic, known.if-sub-quotes.end, grind default_tactic,
            known.scan_escapes.result, known.scan_escapes.ensures.model, known.scan_result.ensures.model))""")})


def nest_steps(target, paths):
    paths(target, "check", "enter_string", "fn enter_string(source: &[u8], tok: Token, nest: &mut Nest)",
          "NestSteps", "Enter", "nest_enter_model", (), ("source.now", "tok", "nest.old", "nest.new"), unit=True,
          evidence="""(grind default_tactic) (known.string_prefix-raw.result, known.string_prefix-raw.ensures.model,
        grind default_tactic)""")
    paths(target, "check", "leave_string", "fn leave_string(nest: &mut Nest)",
          "NestSteps", "Leave", "nest_leave_model", (), ("nest.old", "nest.new"), unit=True)
    paths(target, "check", "top_is_raw", "fn top_is_raw(nest: &Nest) -> bool",
          "NestSteps", "TopIs", "nest_top_model", (), ("nest.now",))
    paths(target, "check", "middle_escapes",
          "fn middle_escapes(source: &[u8], tok: Token, nest: &Nest) -> Result<(), ParseError>",
          "NestSteps", "Middle", "middle_escapes_model", ("-then-top_is_raw",), ("source.now", "tok", "nest.now"), evidence={
              "-then-top_is_raw": """(known.top_is_raw.result, known.top_is_raw.ensures.model,
        inl (known.if-top_is_raw.is, refl))""",
              "": """(known.top_is_raw.result, known.top_is_raw.ensures.model, inr (known.if-top_is_raw.is,
        known.scan_escapes.result, known.scan_escapes.ensures.model, known.scan_result.ensures.model))"""})
    paths(target, "check", "escape_token",
          "fn escape_token(source: &[u8], tok: Token, nest: &mut Nest) -> Result<(), ParseError>",
          "NestSteps", "Token", "escape_token_model", ("-then-eq", "-then-eq-2", "-then-eq-3", "-then-eq-4"),
          ("source.now", "tok", "nest.old", "nest.new"), evidence={
              "-then-eq": "(inl (grind default_tactic, known.string_escapes.ensures.model, known.end-nest))",
              "-then-eq-2": "(inr (inl (grind default_tactic, known.enter_string.ensures.model, refl)))",
              "-then-eq-3": "(inr (inr (inl (grind default_tactic, known.leave_string.ensures.model, refl))))",
              "-then-eq-4": """(inr (inr (inr (inl (grind default_tactic, known.middle_escapes.ensures.model,
        known.end-nest)))))""",
              "": f"""(inr (inr (inr (inr (role_other known.args.tok.kind {' '.join(['(grind default_tactic)'] * 7)},
        known.end-nest, refl)))))""",
          })
    lib = target / "proofs/Lib.antt"
    lib.write_text(link.replace_once(lib.read_text(), "NestSteps use escape_token_model",
                                     "NestSteps use escape_token_model, role_other"))


def escape_loop(target, paths):
    home = "from Rattle.seedbed_python.specs.EscapeLoop use"
    inputs = "known.args.source.now known.args.tokens.now"

    def read(after):
        return f"""(escape_read {inputs} known.loop-index.index known.element-tokens.value known.loop-index.nest
        {after} known.escape_token.result _ (grind default_tactic) known.element-tokens.is
        known.escape_token.ensures.model (grind default_tactic))"""

    loop_steps(target, "check_escapes", ("loop-index = λ now. now.nest.depth ≤ now.index;", """loop-index = λ now.
      now.nest.depth ≤ now.index × WalkNest now.source.now now.tokens.now now.index now.nest;"""),
               (f"{home} Walk as WalkNest", f"{home} begin_escapes, more_escapes, escape_read"),
               (("loop-index-init", f"(grind default_tactic, begin_escapes {inputs} _ (grind default_tactic))"),
                ("loop-index-preserved", f"""(grind default_tactic, more_escapes {inputs} known.loop-index.index
    known.loop-index.nest known.index.result known.borrow-escape_token.new known.loop-index.invariant.1
    {read("known.borrow-escape_token.new")} known.index.is)""")))
    paths(target, "check", "check_escapes", "fn check_escapes(source: &[u8], tokens: &[Token]) -> Result<(), ParseError>",
          "EscapeLoop", "Finished", "end_escapes", ("-in_err-escape_token",), ("source.now", "tokens.now"),
          witnesses=("loop-index.index", "loop-index.nest", "loop-index.invariant.1"), evidence={
              "-in_err-escape_token": f"(inl (_, {read('known.borrow-escape_token.new')}, refl))",
              "": "(inr (grind default_tactic, refl))"})


def stream_loop(target, paths):
    home = "from Rattle.seedbed_python.specs.StreamLoop use"
    inputs = "known.args.source.now known.args.tokens.now"
    state = "known.loop-index.index known.loop-index.run known.loop-index.bang known.loop-index.nest"
    leaf = "λ i. KindSpecial ({way}.is i)"
    hits = way_chain("hit.matches!in-String.is", len(SPECIAL), leaf)
    other = other_chain(target, len(SPECIAL), leaf)
    judged = "known.args.kind known.args.run known.args.bang"
    paths(target, "check", "needs_check", "fn needs_check(kind: TokenKind, run: Run, bang: Bang) -> bool",
          "StreamLoop", "Needs", "needs_model", (), ("kind", "run", "bang"), evidence=f"""(elim known.after-if-open.branch [
        inl way ↦ wanted_value {judged} _ _ way.value-is (elim way.after-if-open-2.branch [
            inl way ↦ elim way.after-if-open-3.branch [
                inl way ↦ elim way.after-if-open-4.branch [
                    inl way ↦ wanted_open {judged} way.if-open.is
                    | inr way ↦ wanted_bytes {judged} way.if-open.is way.if-bytes.is ]
                | inr way ↦ wanted_bang {judged} way.if-open.is way.if-bytes.is way.if-waiting.is ]
            | inr way ↦ wanted_kind {judged} _ way.if-open.is way.if-bytes.is way.if-waiting.is
                (elim way.matches!match-kind.branch [ inl hit ↦ {hits}
                    | inr miss ↦ absurd (grind only (miss.value-is, way.matches!if.is)) ]) ])
        | inr way ↦ wanted_value {judged} _ _ way.value-is (wanted_kind {judged} _
            way.if-open.is way.if-bytes.is way.if-waiting.is
            (elim way.matches!match-kind.branch [ inl hit ↦ absurd (grind only (hit.value-is, way.matches!if.is))
                | inr miss ↦ {other} ])) ])""")
    lib = target / "proofs/Lib.antt"
    lib.write_text(link.replace_once(lib.read_text(), "StreamLoop use needs_model",
                                     "StreamLoop use needs_model, wanted_open, wanted_bytes, wanted_bang, wanted_kind, wanted_value,\n    special as KindSpecial"))
    at = "known.element-tokens.value"
    here = "(grind default_tactic, known.element-tokens.is)"
    need = f"""(subst (NeedsAt {at}.kind known.loop-index.run known.loop-index.bang)
            known.if-not-needs_check.is known.needs_check.ensures.model)"""

    def step(name, law, call):
        return f"(subst ({law}) known.{name}.is known.{call}.ensures.model)"

    mixed = f"MixedAt known.args.source.now {at} known.loop-index.run"
    turned = f"ConvertedAt known.args.source.now {at} known.loop-index.bang"
    nested = f"TokenAt known.args.source.now {at} known.loop-index.nest known.borrow-escape_token.new"
    digits = f"SteppedAt known.args.source.now {at}"
    calls = (("run", mixed, "mixed_step-run"), ("bang", turned, "conversion_step-bang"),
             ("escape_token", nested, "escape_token"), ("int_digits_step", digits, "int_digits_step"))
    passed = [step(f"in_ok-{name}", law, call) for name, law, call in calls]
    failed = [step(f"in_err-{name}", law, call) for name, law, call in calls]
    more = f"""more_stream {inputs} {state} known.index.result {at} known.in_ok-run.field-0 known.in_ok-bang.field-0
        known.borrow-escape_token.new known.loop-index.invariant.4 {here}
        {need}
        {(chr(10) + " " * 8).join(passed)}
        known.index.is"""
    keep = "grind default_tactic, " * 4
    loop_steps(target, "check_stream", ("(now.bang.waiting ≡ false));", """(now.bang.waiting ≡ false)) ×
      WalkStream now.source.now now.tokens.now now.index now.run now.bang now.nest;"""),
               (f"{home} Walk as WalkStream", f"{home} begin_stream, more_stream, skip_stream, Needs as NeedsAt",
                "from Rattle.seedbed_python.specs.MixedStep use Mixed as MixedAt",
                "from Rattle.seedbed_python.specs.ConversionStep use Converted as ConvertedAt",
                "from Rattle.seedbed_python.specs.NestSteps use Token as TokenAt",
                "from Rattle.seedbed_python.specs.DigitStep use Stepped as SteppedAt"),
               (("loop-index-init", f"({keep}begin_stream {inputs} _ (grind default_tactic))"),
                ("loop-index-preserved", f"""({keep}skip_stream {inputs} {state} known.index.result {at}
        known.loop-index.invariant.4 {here} {need} known.index.is)"""),
                ("loop-index-preserved-2", f"({keep}{more})")))
    faults = {
        "run": f"(inl {failed[0]})",
        "bang": f"(inr (_, {passed[0]}, inl {failed[1]}))",
        "escape_token": f"(inr (_, {passed[0]}, inr (_, {passed[1]}, _, inl {failed[2]})))",
        "int_digits_step": f"(inr (_, {passed[0]}, inr (_, {passed[1]}, _, inr ({passed[2]}, {failed[3]}))))",
    }
    evidence = {f"-in_err-{name}": f"(inl ({at}, known.in_err-{name}.field-0, {here}, {need}, {fault}, refl))"
                for name, fault in faults.items()}
    ended = "(inr (grind default_tactic, grind default_tactic))"
    paths(target, "check", "check_stream", "fn check_stream(source: &[u8], tokens: &[Token]) -> Result<(), ParseError>",
          "StreamLoop", "Finished", "end_stream", (*evidence, "-then-waiting"), ("source.now", "tokens.now"),
          witnesses=("loop-index.index", "loop-index.run", "loop-index.bang", "loop-index.nest",
                     "loop-index.invariant.4"), evidence={**evidence, "-then-waiting": ended, "": ended})


def token_pass(target, paths):
    home = "from Rattle.seedbed_python.specs"
    inputs = "known.args.source.now known.args.tokens.now"
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(lib.read_text(), needs, f"""{home}.StreamLoop use Finished as StreamDone
{home}.MixedLoop use Finished as MixedDone
{home}.ConversionLoop use Finished as ConversionsDone
{home}.EscapeLoop use Finished as EscapesDone
{needs}"""))

    def outcome(done, call, state):
        return f"(subst ({done} {inputs}) known.{state}-{call}.is known.{call}.ensures.model)"

    stream = f"(subst (StreamDone {inputs}) (grind default_tactic) known.check_stream.ensures.model)"
    names = (("check_mixed_bytes", "MixedDone"), ("check_conversions", "ConversionsDone"),
             ("check_escapes", "EscapesDone"))
    evidence = {"-in-Ok": f"(inl ({stream}, refl))"}
    stream = stream.replace("(grind default_tactic)", "known.in-Err.is")
    prefix, suffix = f"(inr (_, {stream}, ", "))"
    for name, done in names:
        evidence[f"-in_err-{name}"] = f"{prefix}inl (_, {outcome(done, name, 'in_err')}, refl){suffix}"
        prefix, suffix = f"{prefix}inr ({outcome(done, name, 'in_ok')}, ", f"){suffix}"
    evidence[""] = f"{prefix}known.check_int_digits.ensures.model{suffix}"
    paths(target, "check", "check_tokens",
          "fn check_tokens(source: &[u8], tokens: &[Token]) -> Result<(), ParseError>",
          "CheckChain", "Checked", "checked_tokens", tuple(name for name in evidence if name),
          ("source.now", "tokens.now"), evidence=evidence, label="exact")


def tree_views(target, paths):
    for name, model, proof, arguments, result, specs in (
        ("is_future_feature", "Featured", "featured_model", "source: &[u8], name: TextRange", "bool", "FutureWords"),
        ("feature_name_ok", "Permitted", "permitted_model", "source: &[u8], name: TextRange", "bool", "FutureWords"),
        ("is_future_module", "FromFuture", "from_future_model",
         "source: &[u8], module: Option<TextRange>, level: Option<u32>", "bool", "FutureWords"),
        ("stmt_view_of", "StmtOf", "stmt_of_model", "stmt: &Stmt", "StmtView", "TreeReads"),
        ("stmt_view", "StmtSeen", "stmt_seen_model", "arena: &Tree, id: NodeId", "StmtView", "TreeReads"),
        ("is_add_or_subtract", "Adds", "adds_model", "op: Operator", "bool", "TreeReads"),
        ("is_negation", "Negates", "negates_model", "op: UnaryOperator", "bool", "TreeReads"),
        ("is_string_kind", "Textual", "textual_model", "kind: LiteralKind", "bool", "TreeReads"),
        ("expr_view_of", "ExprOf", "expr_of_model", "expr: &Expr, start: usize", "ExprView", "TreeReads"),
        ("expr_view", "ExprSeen", "expr_seen_model", "arena: &Tree, id: NodeId", "ExprView", "TreeReads"),
        ("is_docstring", "Documented", "documented_model", "arena: &Tree, id: NodeId", "bool", "TreeReads"),
        ("module_body", "Body", "body_model", "arena: &Tree", "Option<NodeList>", "TreeReads"),
        ("alias_name", "AliasSeen", "alias_seen_model", "arena: &Tree, id: NodeId", "Option<TextRange>", "TreeReads"),
        ("future_prefix_start", "Prefixed", "prefixed_model", "arena: &Tree, body: NodeList", "usize", "TreeReads"),
    ):
        inputs = tuple(argument.split(":")[0] + (".now" if "&" in argument else "")
                       for argument in arguments.split(", "))
        inputs = tuple("«module»" if argument == "module" else argument for argument in inputs)
        paths(target, "check", name, f"fn {name}({arguments}) -> {result}", specs, model, proof, (), inputs)


def alias_checks(target, paths):
    tree = "source: &[u8], arena: &Tree"
    refused = "Result<(), ParseError>"
    inputs = "known.args.source.now known.args.arena.now"
    grind = "grind default_tactic"
    paths(target, "check", "check_alias", f"fn check_alias({tree}, id: NodeId) -> {refused}",
          "AliasLoop", "Aliased", "aliased_model", (), ("source.now", "arena.now", "id"),
          evidence=f"""(known.alias_name.result, known.alias_name.ensures.model, elim known.match-alias_name.branch [
        inl way ↦ inr (way.in-Some.field-0, way.in-Some.is, way.feature_name_ok.result,
            way.feature_name_ok.ensures.model, {grind})
        | inr way ↦ inl ({grind}, {grind}) ])""")
    offset = "known.loop-offset.offset"
    names = f"{inputs} known.args.names"
    loop_steps(target, "check_aliases", ("loop-offset = λ _. Unit {0};", """loop-offset = λ now.
      WalkAliases now.source.now now.arena.now now.names now.offset;"""),
               ("from Rattle.seedbed_python.specs.AliasLoop use Walk as WalkAliases",
                "from Rattle.seedbed_python.specs.AliasLoop use begin_aliases, more_aliases, Aliased as AliasedAt"),
               (("loop-offset-init", f"begin_aliases {names}"),
                ("loop-offset-preserved", f"""more_aliases {names} {offset} known.offset.result
        known.list_item.result known.loop-offset.invariant
        ({grind}, known.list_item.ensures.value, elim known.after-match-list_item.branch [
            inl way ↦ inr (way.in-Some.field-0, way.in-Some.is, subst (AliasedAt {inputs} way.in-Some.field-0)
                way.in_ok-check_alias.is way.check_alias.ensures.model)
            | inr way ↦ inl ({grind}, refl) ]) known.offset.is""")))
    paths(target, "check", "check_aliases", f"fn check_aliases({tree}, names: NodeList) -> {refused}",
          "AliasLoop", "Aliases", "end_aliases", ("-in_err-check_alias",), ("source.now", "arena.now", "names"),
          witnesses=("loop-offset.offset", "loop-offset.invariant"), evidence={
              "-in_err-check_alias": f"""(inr ({grind}, known.in-Some.field-0, {grind},
        known.in_err-check_alias.field-0, subst (AliasedAt {inputs} known.in-Some.field-0)
            known.in_err-check_alias.is known.check_alias.ensures.model, refl))""",
              "": f"(inl ({grind}, refl))"})


def future_step(target, paths):
    grind = "grind default_tactic"
    tree = "source: &[u8], arena: &Tree"
    found = """(known.stmt_view.result, known.stmt_view.ensures.model, inr (inr (
        {at}.in-FromImport.module, {at}.in-FromImport.names, {at}.in-FromImport.level, {at}.in-FromImport.is,
        {at}.is_future_module.result, {at}.is_future_module.ensures.model, {rest})))"""
    paths(target, "check", "future_import_step",
          f"fn future_import_step({tree}, id: NodeId) -> Result<bool, ParseError>",
          "FutureScan", "Stepped", "future_step_model", ("-then-not-is_future_module", "-in_err-check_aliases"),
          ("source.now", "arena.now", "id"), evidence={
              "-then-not-is_future_module": found.format(at="known", rest="inl (known.if-not-is_future_module.is, refl)"),
              "-in_err-check_aliases": found.format(at="known", rest=f"""inr (known.if-not-is_future_module.is, _,
            known.check_aliases.ensures.model, {grind})"""),
              "": f"""(elim known.match-stmt_view.branch [
        inl way ↦ {found.format(at="way", rest=f"""inr (way.if-not-is_future_module.is, _,
            way.check_aliases.ensures.model, {grind})""")}
        | inr way ↦ elim way.in-Expression.is [
            inl one ↦ (known.stmt_view.result, known.stmt_view.ensures.model, inl (one.field-0, one.is, way.value-is))
            | inr two ↦ (known.stmt_view.result, known.stmt_view.ensures.model, inr (inl (two.is, way.value-is))) ] ])"""})


def future_scan(target, paths):
    tree = "source: &[u8], arena: &Tree"
    refused = "Result<(), ParseError>"
    inputs = "known.args.source.now known.args.arena.now"
    grind = "grind default_tactic"
    scanning = f"{inputs} known.args.body known.args.from"
    places = (f"{scanning} known.loop-more.index known.match-list_item.index known.loop-more.more"
              " known.match-list_item.more")
    entered = "known.loop-more.invariant known.loop-more-test.is"
    signature = ("fn scan_future_imports(\n    source: &[u8],\n    arena: &Tree,\n    body: NodeList,\n"
                 f"    from: usize,\n) -> {refused}")
    loop_steps(target, "scan_future_imports", ("loop-more = λ _. Unit {0};", """loop-more = λ now.
      WalkFuture now.source.now now.arena.now now.body now.args.from now.index now.more;"""),
               ("from Rattle.seedbed_python.specs.FutureScan use Walk as WalkFuture",
                "from Rattle.seedbed_python.specs.FutureScan use begin_scan_future, empty_scan_future, more_scan_future,\n"
                "    Stepped as SteppedFuture, Scanned as ScannedAt",
                "from Rattle.seedbed_python.specs.TreeViews use Item as ItemOf"),
               (("loop-more-init", f"begin_scan_future {scanning}"), ("loop-more-preserved", f"""elim known.match-list_item.branch [
        inl way ↦ more_scan_future {places} way.in-Some.field-0 {entered}
            (subst (ItemOf known.args.arena.now known.args.body known.loop-more.index) way.in-Some.is
                known.list_item.ensures.value)
            (subst (SteppedFuture {inputs} way.in-Some.field-0) ({grind}) way.future_import_step-more.ensures.model)
            ({grind})
        | inr way ↦ empty_scan_future {places} {entered}
            (subst (ItemOf known.args.arena.now known.args.body known.loop-more.index) ({grind})
                known.list_item.ensures.value) ({grind}) ({grind}) ]""")))
    paths(target, "check", "scan_future_imports", signature,
          "FutureScan", "Scanned", "end_scan_future", ("-in_err-more",),
          ("source.now", "arena.now", "body", "from"), evidence={
              "-in_err-more": f"""(inr (known.loop-more-test.is, known.in-Some.field-0, subst (ItemOf known.args.arena.now
        known.args.body known.loop-more.index) known.in-Some.is known.list_item.ensures.value, known.in_err-more.field-0,
        subst (SteppedFuture {inputs} known.in-Some.field-0) known.in_err-more.is
            known.future_import_step-more.ensures.model, refl))""",
              "": f"(inl ({grind}, refl))"},
          witnesses=("loop-more.index", "loop-more.more", "loop-more.invariant"))
    paths(target, "check", "check_future_imports", f"fn check_future_imports({tree}) -> {refused}",
          "FutureScan", "Future", "future_model", (), ("source.now", "arena.now"),
          evidence=f"""(known.module_body.result, known.module_body.ensures.model, elim known.match-module_body.branch [
        inl way ↦ inr (way.in-Some.field-0, way.in-Some.is, way.future_prefix_start.result,
            way.future_prefix_start.ensures.model, subst (ScannedAt {inputs} way.in-Some.field-0
                way.future_prefix_start.result) ({grind}) way.scan_future_imports.ensures.model)
        | inr way ↦ inl ({grind}, {grind}) ])""", label="exact")


def complex_values(target, paths):
    tree = "source: &[u8], arena: &Tree"
    seen = ("source.now", "arena.now", "id")
    grind = "grind default_tactic"
    viewed = "(known.expr_view.result, known.expr_view.ensures.model, elim known.match-expr_view.branch ["
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(lib.read_text(), needs,
                                     f"from Rattle.seedbed_python.specs.ComplexValue use NumberWith as NumberIs\n{needs}"))
    paths(target, "check", "is_number_kind", "fn is_number_kind(kind: LiteralKind) -> bool",
          "ComplexValue", "Numeric", "numeric_model", (), ("kind",))
    paths(target, "check", "range_at", "fn range_at(arena: &Tree, id: NodeId) -> TextRange",
          "TreeReads", "RangeSeen", "range_seen_model", (), ("arena.now", "id"))
    paths(target, "check", "is_imaginary", "fn is_imaginary(source: &[u8], range: TextRange) -> bool",
          "ComplexValue", "Imaginary", "complex_imaginary_model", (), ("source.now", "range"))
    paths(target, "check", "is_number_with", f"fn is_number_with({tree}, id: NodeId, imaginary: bool) -> bool",
          "ComplexValue", "NumberWith", "number_with_model", (), (*seen, "imaginary"), evidence=f"""{viewed}
        inl way ↦ inr (way.in-Constant.field-0.kind, {grind}, way.is_number_kind.result,
            way.is_number_kind.ensures.model, elim way.after-if-is_number_kind.branch [
                inl hit ↦ inr (hit.if-is_number_kind.is, hit.range_at.result, hit.range_at.ensures.model,
                    hit.is_imaginary.result, hit.is_imaginary.ensures.model, {grind})
                | inr off ↦ elim off.not-then-is_number_kind.branch [
                    inl a ↦ inl (a.if-is_number_kind.is, {grind})
                    | inr b ↦ inr (b.if-is_number_kind.is, b.range_at.result, b.range_at.ensures.model,
                        b.is_imaginary.result, b.is_imaginary.ensures.model, {grind}) ] ])
        | inr way ↦ inl (elim way.in-Negated.is [ inl a ↦ {grind} | inr b ↦
            elim b [ inl c ↦ {grind} | inr d ↦ {grind} ] ], {grind}) ])""")
    paths(target, "check", "is_real_part", f"fn is_real_part({tree}, id: NodeId) -> bool",
          "ComplexValue", "RealPart", "real_part_model", (), seen, evidence=f"""{viewed}
        inl way ↦ inr (way.in-Negated.field-0, {grind}, subst (NumberIs known.args.source.now known.args.arena.now
            way.in-Negated.field-0 false) ({grind}) way.is_number_with.ensures.model)
        | inr rest ↦ elim rest [
            inl way ↦ inr (known.args.id, {grind}, subst (NumberIs known.args.source.now known.args.arena.now
                known.args.id false) ({grind}) way.is_number_with-in-Constant.ensures.model)
            | inr way ↦ inl (elim way.in-Sum.is [ inl a ↦ {grind} | inr b ↦ {grind} ], {grind}) ] ])""")
    paths(target, "check", "check_complex_value", f"fn check_complex_value({tree}, id: NodeId) -> Result<(), ParseError>",
          "ComplexValue", "ComplexAt", "complex_value_model", (), seen, evidence=f"""{viewed}
        inl way ↦ inr ((way.in-Sum.left, (way.in-Sum.right, way.in-Sum.start)), {grind}, way.is_real_part.result,
            way.is_real_part.ensures.model, elim way.after-if-is_real_part.branch [
                inl hit ↦ inr (hit.if-is_real_part.is, hit.is_number_with.result, hit.is_number_with.ensures.model,
                    {grind})
                | inr off ↦ elim off.not-then-is_real_part.branch [
                    inl a ↦ inl (a.if-is_real_part.is, {grind})
                    | inr b ↦ inr (b.if-is_real_part.is, b.is_number_with.result, b.is_number_with.ensures.model,
                        {grind}) ] ])
        | inr way ↦ inl (elim way.in-Constant.is [ inl a ↦ {grind} | inr b ↦
            elim b [ inl c ↦ {grind} | inr d ↦ {grind} ] ], {grind}) ])""")


def mark_steps(target, paths):
    grind = "grind default_tactic"
    marks = ("marks.old", "marks.new")
    paths(target, "check", "mark", "fn mark(marks: &mut [bool], id: NodeId)",
          "MarkOps", "Marked", "marked_model", (), ("marks.old", "id", "marks.new"), unit=True)
    paths(target, "check", "mark_optional", "fn mark_optional(marks: &mut [bool], id: Option<NodeId>)",
          "MarkOps", "Optional", "mark_optional_model", (), ("marks.old", "id", "marks.new"), unit=True,
          evidence=f"""(elim known.after-match-id.branch [
        inl way ↦ inr (way.in-Some.field-0, way.in-Some.is, subst (MarkedAs known.args.marks.old way.in-Some.field-0)
            ({grind}) way.mark.ensures.model)
        | inr way ↦ inl ({grind}, {grind}) ])""")
    keys = "known.args.source.now known.args.arena.now known.args.keys"
    offset = "known.loop-offset.offset"
    loop_steps(target, "check_complex_keys", ("loop-offset = λ _. Unit {0};", """loop-offset = λ now.
      WalkKeysAt now.source.now now.arena.now now.keys now.offset;"""),
               ("from Rattle.seedbed_python.specs.VisitOps use WalkKeys as WalkKeysAt",
                "from Rattle.seedbed_python.specs.VisitOps use begin_keys, more_keys",
                "from Rattle.seedbed_python.specs.ComplexValue use ComplexAt as ComplexIs",
                "from Rattle.seedbed_python.specs.MarkOps use Marked as MarkedAs"),
               (("loop-offset-init", f"begin_keys {keys}"),
                ("loop-offset-preserved", f"""more_keys {keys} {offset} known.offset.result
        known.list_item.result known.loop-offset.invariant
        ({grind}, known.list_item.ensures.value, elim known.after-match-list_item.branch [
            inl way ↦ inr (way.in-Some.field-0, way.in-Some.is, subst (ComplexIs known.args.source.now
                known.args.arena.now way.in-Some.field-0) way.in_ok-check_complex_value.is
                way.check_complex_value.ensures.model)
            | inr way ↦ inl ({grind}, refl) ]) known.offset.is""")))
    paths(target, "check", "check_complex_keys",
          "fn check_complex_keys(source: &[u8], arena: &Tree, keys: NodeList) -> Result<(), ParseError>",
          "VisitOps", "Keys", "end_keys", ("-in_err-check_complex_value",), ("source.now", "arena.now", "keys"),
          witnesses=("loop-offset.offset", "loop-offset.invariant"), evidence={
              "-in_err-check_complex_value": f"""(inr ({grind}, known.in-Some.field-0, {grind},
        known.in_err-check_complex_value.field-0, subst (ComplexIs known.args.source.now known.args.arena.now
            known.in-Some.field-0) known.in_err-check_complex_value.is known.check_complex_value.ensures.model, refl))""",
              "": f"(inl ({grind}, refl))"})
    listed = "known.args.arena.now known.args.list known.args.marks.old"
    loop_steps(target, "mark_list", ("loop-offset = λ now. Keeps now.args.marks.old now.marks.old;",
                                     """loop-offset = λ now. Keeps now.args.marks.old now.marks.old ×
      WalkMarksAt now.arena.now now.list now.args.marks.old now.offset now.marks.old;"""),
               ("from Rattle.seedbed_python.specs.MarkOps use WalkMarks as WalkMarksAt",
                "from Rattle.seedbed_python.specs.MarkOps use begin_marks, more_marks"),
               (("loop-offset-init", f"({grind}, begin_marks {listed})"),
                ("loop-offset-preserved", f"""({grind}, more_marks {listed} {offset} known.offset.result
        known.loop-offset.marks known.after-match-list_item.marks known.list_item.result known.loop-offset.invariant.1
        ({grind}) known.list_item.ensures.value (elim known.after-match-list_item.branch [
            inl way ↦ inr (way.in-Some.field-0, way.in-Some.is, subst (MarkedAs known.loop-offset.marks
                way.in-Some.field-0) ({grind}) way.mark.ensures.model)
            | inr way ↦ inl ({grind}, {grind}) ]) known.offset.is)""")))
    paths(target, "check", "mark_list", "fn mark_list(arena: &Tree, marks: &mut [bool], list: NodeList)",
          "MarkOps", "Listed", "end_marks", (), ("arena.now", "list", *marks), unit=True,
          witnesses=("loop-offset.offset", "loop-offset.marks", "loop-offset.invariant.1"), evidence=f"({grind}) ({grind})")


def branches(at, arms, depth=0):
    name, body = arms[0]
    if len(arms) == 1:
        return f"(let {name} = {at} in {body})"
    rest = f"rest{depth}"
    if len(arms) == 2:
        name, last = arms[1]
        return f"(elim {at} [\n        inl {name} ↦ {body}\n        | inr {name} ↦ {last} ])"
    return f"(elim {at} [\n        inl {name} ↦ {body}\n        | inr {rest} ↦ {branches(rest, arms[1:], depth + 1)} ])"


def visit_steps(target, paths):
    grind = "grind default_tactic"
    marks = ("marks.old", "marks.new")
    seen = "arena: &Tree, marks: &mut [bool]"
    whole = "\n    source: &[u8],\n    arena: &Tree,\n    marks: &mut [bool],\n"
    refused = "Result<(), ParseError>"
    inputs = "known.args.source.now known.args.arena.now"
    old = "known.args.marks.old"
    last = "known.end-marks"

    def listed(call, same, there, last=last):
        return f"(listed_to known.args.arena.now _ _ {old} _ _ _ ({same}) {last} ({there}) {call}.ensures.model)"

    def carried(shape, there, body):
        return (f"(_, {shape}, sequence_to known.args.arena.now _ _ {old} _ _ _ ({body[0]}) {last} {there}\n"
                f"            {body[1]})")

    row = {1: "just_one", 2: "both_lists", 4: "four_lists"}

    def unmoved(at, variants):
        return branches(f"{at}.branch", [("arm", f"(_, arm.in-{name}.is, joined {last} way.marks-is)")
                                         for name in variants])

    def grouped(at, variants, fields, body, there):
        arms = []
        for name in variants:
            lists = " ".join(f"(arm.{field}-is i).now" for field in fields)
            arms.append(("arm", carried(f"arm.in-{name}.is", there, (f"λ i. {row[len(fields)]} {lists}", body))))
        return branches(f"{at}.branch", arms)

    module = branches("known.after-match-module.branch", [
        ("way", grouped("way.after-match-module-3", ("Module", "Interactive"), ("body",),
                        "way.mark_list.ensures.model", "way.marks-is")),
        ("way", unmoved("way.after-match-module-2", ("Expression", "FunctionType")))])
    quiet = ("Return", "Delete", "Assign", "TypeAlias", "AugAssign", "AnnAssign", "Raise", "Assert", "Import",
             "ImportFrom", "Global", "Nonlocal", "Expr", "Pass", "Break", "Continue")
    tried = "(_, way.mark_list-3.ensures.model, (_, way.mark_list-4.ensures.model," \
            " (_, way.mark_list-5.ensures.model, way.mark_list-6.ensures.model)))"
    statement = branches("known.after-match-stmt.branch", [
        ("way", carried("way.in-Match.is", "way.marks-is", ("λ _. just_one way.in-Match.cases",
                                                              "way.mark_list.ensures.model"))),
        ("way", grouped("way.after-match-stmt-5", ("FunctionDef", "AsyncFunctionDef", "ClassDef", "With", "AsyncWith"),
                        ("body",), "way.mark_list-2.ensures.model", "way.marks-is")),
        ("way", grouped("way.after-match-stmt-4", ("For", "AsyncFor", "While", "If"), ("body", "orelse"),
                        "way.mark_branches.ensures.model.1", "way.marks-is")),
        ("way", grouped("way.after-match-stmt-3", ("Try", "TryStar"), ("body", "handlers", "orelse", "finalbody"),
                        tried, "way.marks-is")),
        ("way", unmoved("way.after-match-stmt-2", quiet))])

    def worked(shape, body):
        return (f"(work_to {inputs} _ {old} _ _ _ _ _ _ {shape} {last} way.marks-is way.value-is\n"
                f"            ({body}))")

    several = [("arm", worked(f"arm.in-{name}.is",
                              f"{listed('way.mark_list-2', 'λ i. (arm.patterns-is i).now', 'refl', 'refl')}, refl"))
               for name in ("MatchSequence", "MatchOr")]
    pattern = branches("known.after-match-pattern.branch", [
        ("way", worked("way.in-MatchValue.is", "way.check_complex_value.ensures.model, refl")),
        ("way", worked("way.in-MatchMapping.is",
                       "way.mark_list.ensures.model, way.check_complex_keys.ensures.model")),
        ("way", worked("way.in-MatchClass.is", "_, way.mark_list-in-MatchClass.ensures.model,"
                       " way.mark_list-in-MatchClass-2.ensures.model, refl")),
        ("way", worked("way.in-MatchAs.is", "way.mark_optional.ensures.model, refl")),
        ("way", branches("way.after-match-pattern-3.branch", several)),
        ("way", branches("way.after-match-pattern-2.branch", [("arm", worked(f"arm.in-{name}.is", "refl, refl"))
                                                              for name in ("MatchSingleton", "MatchStar")]))])

    def kinded(shape, body):
        return f"(kind_to {inputs} _ {old} _ _ _ _ {shape} {last} way.marks-is ({body}))"

    kind = branches("known.match-kind.branch", [
        *(("way", kinded(f"way.in-{name}.is", f"way.{call}.ensures.model, refl"))
          for name, call in (("Mod", "mark_module"), ("Stmt", "mark_statement"), ("MatchCase", "mark_case"),
                             ("ExceptHandler", "mark_handler"))),
        ("way", branches("way.in-Expr.is", [("arm", kinded("arm.is", "refl, refl"))] * 9))])
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(lib.read_text(), needs, f"""from Rattle.seedbed_python.specs.MarkOps use Listed as ListedAt
from Rattle.seedbed_python.specs.VisitOps use PatternAt as PatternIs, listed_to, sequence_to, work_to, kind_to,
    seen_kind, shown_none, joined, just_one, both_lists, four_lists
{needs}"""))
    paths(target, "check", "mark_module", f"fn mark_module({seen}, module: &Mod)",
          "VisitOps", "Module", "visit_module_model", (), ("arena.now", "module.now", *marks), unit=True,
          evidence=module)
    paths(target, "check", "mark_branches", f"fn mark_branches({seen}, body: NodeList, orelse: NodeList)",
          "VisitOps", "Branches", "visit_branches_model", (), ("arena.now", "body", "orelse", *marks), unit=True,
          evidence=f"""(known.borrow-mark_list.new, known.mark_list.ensures.model,
        subst (ListedAt known.args.arena.now known.args.orelse known.borrow-mark_list.new) ({grind})
            known.mark_list-2.ensures.model)""")
    paths(target, "check", "mark_statement", f"fn mark_statement({seen}, stmt: &Stmt)",
          "VisitOps", "Statement", "visit_statement_model", (), ("arena.now", "stmt.now", *marks), unit=True,
          evidence=statement)
    paths(target, "check", "mark_case", f"fn mark_case({seen}, case: &MatchCase)",
          "VisitOps", "Case", "visit_case_model", (), ("arena.now", "case.now", *marks), unit=True,
          evidence=f"""(known.borrow-mark.new, known.mark.ensures.model,
        subst (ListedAt known.args.arena.now known.args.case.now.body known.borrow-mark.new) ({grind})
            known.mark_list.ensures.model)""")
    paths(target, "check", "mark_handler", f"fn mark_handler({seen}, handler: &ExceptHandler)",
          "VisitOps", "Handler", "visit_handler_model", (), ("arena.now", "handler.now", *marks), unit=True,
          evidence=f"""(known.fields_of-handler.type_, known.fields_of-handler.name,
        known.fields_of-handler.body, known.fields_of-handler.is, {listed("known.mark_list", "refl", "refl")})""")
    paths(target, "check", "visit_pattern", f"fn visit_pattern({whole}    pattern: &Pattern,\n) -> {refused}",
          "VisitOps", "PatternAt", "visit_pattern_model", (), ("source.now", "arena.now", "pattern.now", *marks),
          evidence=pattern)
    paths(target, "check", "visit_kind", f"fn visit_kind({whole}    kind: &NodeKind,\n) -> {refused}",
          "VisitOps", "KindAt", "visit_kind_model", ("-in-Pattern",), ("source.now", "arena.now", "kind.now", *marks),
          evidence={
              "-in-Pattern": f"""(_, known.in-Pattern.is, subst (λ new. PatternIs known.args.source.now
        known.args.arena.now known.in-Pattern.field-0 known.args.marks.old new known.visit_pattern.result) ({grind})
            known.visit_pattern.ensures.model)""",
              "": kind})
    paths(target, "check", "visit_marked", f"fn visit_marked({whole}    index: usize,\n) -> {refused}",
          "VisitOps", "VisitAt", "visit_model", (), ("source.now", "arena.now", "marks.old", "index", "marks.new"),
          evidence=f"""(elim known.match-kind_at_index.branch [
        inl way ↦ seen_kind {inputs} {old} known.args.index _ _ _ _ _ _ way.in-Some.field-0
            known.kind_at_index.ensures.value way.in-Some.is {last} way.marks-is way.value-is
            way.visit_kind.ensures.model
        | inr way ↦ inl (shown_none _ _ known.kind_at_index.ensures.value way.in-None.is,
            joined {last} way.marks-is, way.value-is) ])""")


def mark_loops(target, paths):
    grind = "grind default_tactic"
    inputs = "known.args.source.now known.args.arena.now"
    old = "known.args.marks.old"
    changes = ("source.now", "arena.now", "marks.old", "marks.new")
    seen = "source: &[u8], arena: &Tree"
    refused = "Result<(), ParseError>"
    parts = "Rattle.seedbed_python.specs.ComplexParts"
    scans = "Rattle.seedbed_python.specs.MarkScan"
    loop_steps(target, "fresh_marks", ("× Empty now.marks;", """× Empty now.marks ×
      WalkFreshMarks now.args.count now.index now.marks;"""),
               (f"from {parts} use WalkFresh as WalkFreshMarks", f"from {parts} use begin_fresh, more_fresh, blank_push"),
               (("loop-index-init", f"""({grind}, {grind}, {grind},
        begin_fresh known.args.count known.new-marks.result ({grind}))"""),
                ("loop-index-preserved", f"""({grind}, {grind},
        blank_push known.loop-index.marks known.borrow-push.new known.loop-index.invariant.2 ({grind}),
        more_fresh known.args.count known.loop-index.index known.index.result known.loop-index.marks
            known.borrow-push.new known.loop-index.invariant.3 known.loop-index-test.is
            (grind only (known.ranges.count, known.wide_words.address_space)) known.loop-index.invariant.1
            ({grind}) known.index.is)""")))
    paths(target, "check", "fresh_marks", "fn fresh_marks(count: usize) -> Vec<bool>",
          "ComplexParts", "Fresh", "end_fresh", (), ("count",),
          witnesses=("loop-index.index", "loop-index.invariant.3"))
    paths(target, "check", "count_marked", "fn count_marked(marks: &[bool]) -> usize",
          "MarkCount", "Counted", "count_model", (), ("marks.now",))
    spot = f"({grind}, known.index.is, {grind}, {grind})"
    visiting = f"{inputs} known.loop-index.marks known.index.result"
    scanning = f"{inputs} known.loop-changed.marks"
    scanned = "known.borrow-scan_marked.new"
    loop_steps(target, "scan_marked", ("× Keeps now.args.marks.old now.marks.old;", """× Keeps now.args.marks.old now.marks.old ×
      WalkScanAt now.source.now now.arena.now now.args.marks.old now.index now.marks.old;"""),
               (f"from {scans} use WalkScan as WalkScanAt", f"from {scans} use begin_scan_marks, skip_scan_marks, more_scan_marks,\n    ScanAt as ScannedMarks, WalkScan as WalkScanAt",
                "from Rattle.seedbed_python.specs.VisitOps use VisitAt as VisitedAt"),
               (("loop-index-init", f"""({grind}, {grind},
        begin_scan_marks {inputs} {old} known.len-index.result ({grind}))"""),
                ("loop-index-preserved", f"""({grind}, {grind}, elim known.if-marks.branch [
        inl way ↦ more_scan_marks {inputs} {old} known.loop-index.index known.index.result known.loop-index.marks
            known.if-marks.marks known.loop-index.invariant.2 {spot}
            (subst (λ new. VisitedAt {visiting} new (Ok tt)) ({grind})
                (subst (VisitedAt {visiting} way.borrow-visit_marked.new) way.in_ok-visit_marked.is
                    way.visit_marked.ensures.model))
        | inr way ↦ subst (WalkScanAt {inputs} {old} known.index.result) ({grind})
            (skip_scan_marks {inputs} {old} known.loop-index.index known.index.result known.loop-index.marks
                known.loop-index.invariant.2 {spot}) ])""")))
    paths(target, "check", "scan_marked", f"fn scan_marked({seen}, marks: &mut [bool]) -> {refused}",
          "MarkScan", "ScanAt", "end_scan_marks", ("-in_err-visit_marked",), changes,
          witnesses=("loop-index.index", "loop-index.marks", "loop-index.invariant.2"), evidence={
              "-in_err-visit_marked": f"""(inr (known.index.result, {spot}, known.in_err-visit_marked.field-0,
        subst (λ new. VisitedAt {visiting} new (Err known.in_err-visit_marked.field-0)) ({grind})
            (subst (VisitedAt {visiting} known.borrow-visit_marked.new) known.in_err-visit_marked.is
                known.visit_marked.ensures.model), refl))""",
              "": f"(inl ({grind}, {grind}, refl))"})
    loop_steps(target, "grow_marks", ("× now.before ≤ length now.marks.old;", """× now.before ≤ length now.marks.old ×
      WalkGrowAt now.source.now now.arena.now now.args.marks.old now.marks.old now.before now.changed;"""),
               (f"from {scans} use WalkGrow as WalkGrowAt", f"from {scans} use begin_grow, more_grow"),
               (("loop-changed-init", f"""({grind}, {grind}, {grind},
        begin_grow {inputs} {old} known.count_marked-before.result known.count_marked-before.ensures.model)"""),
                ("loop-changed-preserved", f"""({grind}, {grind}, {grind},
        more_grow {inputs} {old} known.loop-changed.marks {scanned} known.loop-changed.before
            known.count_marked-after.result known.loop-changed.changed _ known.loop-changed.invariant.3
            known.loop-changed-test.is (subst (ScannedMarks {scanning} {scanned}) known.in_ok-scan_marked.is
                known.scan_marked.ensures.model) known.count_marked-after.ensures.model ({grind}))""")))
    paths(target, "check", "grow_marks", f"fn grow_marks({seen}, marks: &mut [bool]) -> {refused}",
          "MarkScan", "GrowAt", "end_grow", ("-in_err-scan_marked",), changes,
          witnesses=("loop-changed.marks", "loop-changed.before", "loop-changed.changed", "loop-changed.invariant.3"),
          evidence={
              "-in_err-scan_marked": f"""(inr (known.loop-changed-test.is, known.in_err-scan_marked.field-0,
        subst (λ new. ScannedMarks {scanning} new (Err known.in_err-scan_marked.field-0)) ({grind})
            (subst (ScannedMarks {scanning} {scanned}) known.in_err-scan_marked.is known.scan_marked.ensures.model),
        refl))""",
              "": f"(inl ({grind}, {grind}, refl))"})
    looked = "known.kind_at_index.ensures.value"
    others = branches("way.in_default.is", [
        ("arm", f"pattern_absent _ _ way.in-Some.field-0 _ {looked} way.in-Some.is arm.is refl")] * 13)
    missed = branches("known.not-in-Some.branch", [
        ("way", f"pattern_none _ _ {looked} way.in-None.is"), ("way", others)])
    loop_steps(target, "has_pattern", ("loop-index = λ _. Unit {0};", """loop-index = λ now.
      WalkPatternsAt now.arena.now now.index;"""),
               (f"from {parts} use WalkPatterns as WalkPatternsAt", f"from {parts} use begin_patterns, more_patterns, pattern_here, pattern_absent,\n    pattern_none, Fresh as FreshMarks",
                f"from {scans} use GrowAt as GrownAt"),
               (("loop-index-init", "begin_patterns known.args.arena.now"),
                ("loop-index-preserved", f"""more_patterns known.args.arena.now known.loop-index.index known.index.result
        known.loop-index.invariant ({grind}) {missed} known.index.is""")))
    paths(target, "check", "has_pattern", "fn has_pattern(arena: &Tree) -> bool",
          "ComplexParts", "Patterned", "end_patterns", ("-in-Pattern",), ("arena.now",),
          witnesses=("loop-index.index", "loop-index.invariant"), evidence={
              "-in-Pattern": f"""(inr ({grind}, pattern_here _ _ known.in-Some.field-0 known.in-Pattern.field-0
        known.kind_at_index.ensures.value known.in-Some.is known.in-Pattern.is, refl))""",
              "": f"(inl ({grind}, refl))"})
    found = "known.has_pattern.result, known.has_pattern.ensures.model"
    planted = f"""{found}, inr (known.if-not-has_pattern.is, known.fresh_marks-marks.result,
        subst (λ count. FreshMarks count known.fresh_marks-marks.result) ({grind}) known.fresh_marks-marks.ensures.model"""
    grown = "known.deref_mut-2.result.new"
    paths(target, "check", "check_complex_parts", f"fn check_complex_parts({seen}) -> {refused}",
          "ComplexParts", "Complex", "complex_parts_model", ("-then-not-has_pattern", "-then-root-len"),
          ("source.now", "arena.now"), evidence={
              "-then-not-has_pattern": f"({found}, inl (known.if-not-has_pattern.is, refl))",
              "-then-root-len": f"({planted}, inl ({grind}, refl)))",
              "": f"""({planted}, inr ({grind}, {grown}, subst (λ old. GrownAt {inputs} old {grown}
        known.grow_marks.result) ({grind}) known.grow_marks.ensures.model)))"""}, label="exact")


def whole_check(target, paths):
    home = "Rattle.seedbed_python.specs"
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    lib.write_text(link.replace_once(lib.read_text(), needs, f"""from {home}.CheckChain use Checked as TokensChecked
from {home}.FutureScan use Future as FutureChecked
from {home}.WholeCheck use Whole as WholeChecked
from {home}.WholeFile use Parse as WholeParsed
{needs}"""))
    stream = "known.args.source.now known.args.tokens.now"
    trees = "known.args.source.now known.args.arena.now"
    call = "known.check_future_imports.ensures.exact"
    tokens = (f"subst (TokensChecked {stream}) known.in_{{}}-check_tokens.is"
              " known.check_tokens.ensures.exact")
    future = f"subst (FutureChecked {trees}) known.in_{{}}-check_future_imports.is\n        {call}"
    first = tokens.format("ok")
    evidence = {
        "-in_err-check_tokens": f"(inl (known.in_err-check_tokens.field-0, {tokens.format('err')}, refl))",
        "-in_err-check_future_imports": f"""(inr ({first},
    inl (known.in_err-check_future_imports.field-0, {future.format('err')}, refl)))""",
        "": f"""(inr ({first},
    inr ({future.format('ok')}, known.check_complex_parts.ensures.exact)))"""}
    paths(target, "check", "check",
          "pub fn check(source: &[u8], tokens: &[Token], arena: &Tree) -> Result<(), ParseError>",
          "WholeCheck", "Whole", "whole_check", tuple(name for name in evidence if name),
          ("source.now", "tokens.now", "arena.now"), evidence=evidence, label="exact")
    parse = f"subst (WholeParsed {stream}) known.in_{{}}-arena.is known.parse-arena.ensures.whole"
    tested = f"subst (WholeChecked {stream} known.in_ok-arena.field-0) known.in_{{}}-check.is known.check.ensures.exact"
    evidence = {
        "-in_err-arena": f"(inl (known.in_err-arena.field-0, {parse.format('err')}, refl))",
        "-in_err-check": f"""(inr (known.in_ok-arena.field-0, {parse.format('ok')},
    inl (known.in_err-check.field-0, {tested.format('err')}, refl)))""",
        "": f"""(inr (known.in_ok-arena.field-0, {parse.format('ok')},
    inr ({tested.format('ok')}, refl)))"""}
    paths(target, "check", "parse_checked",
          "pub fn parse_checked(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError>",
          "WholeCheck", "Outcome", "whole_outcome", ("-in_err-arena", "-in_err-check"),
          ("source.now", "tokens.now"), evidence=evidence, label="exact")


def whole_correct(target, paths):
    for module, name, model, proof, label, branches in (
        ("parser", "parse", "Parsed", "whole_parsed", "whole", ("-in_err-state", "-in_err-found", "-in_err-refusal")),
        ("check", "parse_checked", "Correct", "whole_correct", "exact", ("-in_err-arena", "-in_err-check")),
    ):
        paths(target, module, name,
              f"pub fn {name}(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError>",
              "WholeCorrect", model, proof, branches, ("source.now", "tokens.now"), label="correct",
              evidence={branch: f"({module}-{name}-returns{branch}-clause-{label} known)"
                        for branch in (*branches, "")})


def digit_loop(target, paths):
    home = "Rattle.seedbed_python.specs.DigitLoop"
    invariant = target / "proofs/Invariants.antt"
    text = link.replace_once(invariant.read_text(), "DigitLimit now.source.now now.tokens.now now.index;",
                             """DigitLimit now.source.now now.tokens.now now.index ×
      WalkLimits now.source.now now.tokens.now now.index tt;""")
    invariant.write_text(f"from {home} use Walk as WalkLimits\n{text}")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {home} use begin_digits, more_digits, digit_read\n{needs}")
    inputs = "known.args.source.now known.args.tokens.now"
    read = f"""(digit_read {inputs} known.loop-index.index known.element-tokens.value known.int_digits_step.result _
        (grind default_tactic) known.element-tokens.is known.int_digits_step.ensures.model"""
    more = f"""(grind default_tactic, grind default_tactic,
    more_digits {inputs} known.loop-index.index tt known.index.result tt known.loop-index.invariant.2
        {read} (grind default_tactic)) known.index.is)"""
    first = f"(grind default_tactic, grind default_tactic, begin_digits {inputs})"
    for part, proof in (("init", first), ("preserved", more)):
        goal = f"check-check_int_digits-loop-index-{part}"
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"\npub {goal} {{𝓁}} : {goal}-goal {{𝓁}}\n{goal} known = {proof}\n"
    lib.write_text(text)
    paths(target, "check", "check_int_digits",
          "fn check_int_digits(source: &[u8], tokens: &[Token]) -> Result<(), ParseError>",
          "DigitLoop", "Finished", "end_digits", ("-in_err-int_digits_step",), ("source.now", "tokens.now"),
          witnesses=("loop-index.index", "loop-index.invariant.2"), evidence={
              "-in_err-int_digits_step": f"(inl (_, {read} (grind default_tactic)), refl))",
              "": "(inr (grind default_tactic, refl))",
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
        (grind only (ok, known.in_ok-arena.is)) known.check.ensures.model, λ hit. grind default_tactic))"""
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
        (grind only (ok, known.in_ok-arena.is)) known.check.ensures.plain, λ hit. grind default_tactic))"""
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
