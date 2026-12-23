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
