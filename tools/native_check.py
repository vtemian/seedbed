import link_rattle as link


def attach(target, paths):
    source = target / "src/check.rt"
    text = source.read_text()
    anchor = "ghost { use Rattle.seedbed_python.specs.IntDigits as digits };"
    text = link.replace_once(text, anchor, anchor + "\nghost { use Rattle.seedbed_python.specs.Quiet as quiet };")
    stream = "quiet.Quiet tokens.now → result ≡ Ok tt"
    tree = "quiet.Empty arena.now → result ≡ Ok tt"
    clauses = {
        "needs_check": "quiet.Plain kind → run.open ≡ false → run.bytes ≡ false → bang.waiting ≡ false → result ≡ false",
        "check_stream": stream,
        "check_tokens": stream,
        "module_body": "quiet.Empty arena.now → (b : types.tree-NodeList) → result ≡ Some b → b.len ≡ 0",
        "scan_future_imports": "body.len ≡ 0 → result ≡ Ok tt",
        "check_future_imports": tree,
        "has_pattern": "quiet.Empty arena.now → result ≡ false",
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
    paths(target, "check", "check",
          "pub fn check(source: &[u8], tokens: &[Token], arena: &Tree) -> Result<(), ParseError>",
          "CheckEmpty", "Check", "check_model", ("-in_err-check_tokens", "-in_err-check_future_imports"),
          ("tokens.now", "arena.now"))
