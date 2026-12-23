def signature(name):
    if name == "atom_parenthesized":
        return """fn atom_parenthesized(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId>"""
    return f"fn {name}(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId>"


def strings():
    def test(n, record):
        at = ("at", "at-then-not-at", "at-then-not-at-2")[n]
        owner = "known" if n == 0 else record
        return f"grind only ({owner}.{at}.ensures.value, {record}.if-not-{at}.is)"

    def matched(n):
        trigger = ("inl", "inr (inl", "inr (inr")[n]
        present = test(n, "way")
        hint = f"{trigger} ({present})" + (")" if n else "")
        result = f"inl ({present}, known.parse_strings.ensures.lookup (ready ({hint})))"
        for k in reversed(range(n)):
            result = f"inr ({test(k, 'way')}, {result})"
        return result

    miss = "(grind default_tactic)"
    for n in reversed(range(3)):
        miss = f"inr ({test(n, 'known')}, {miss})"
    return {
        "-then-not-at": f"(λ _. {miss})",
        "": f"""(λ ready. elim known.not-then-not-at.branch [
        | inl way ↦ {matched(0)}
        | inr rest ↦ elim rest [
          | inl way ↦ {matched(1)}
          | inr way ↦ {matched(2)}
        ]
      ])""",
    }


def guards(target, paths, args):
    def link(name, model, proof, facts):
        paths(target, "parser/expression", name, signature(name), "AtomGate", model, proof,
              tuple(k for k in facts if k), args, recursive=True, evidence=facts, label="gate")

    link("atom_strings", "Strings", "atom_strings_model", strings())
    for name, result, choices in (
        ("atom_parenthesized", "Parens", 3),
        ("atom_bracketed", "Brackets", 2),
        ("atom_braced", "Braces", 4),
    ):
        paths_after_opener = [""]
        for n in range(1, choices):
            suffix = f"-{n}" if n > 1 else ""
            paths_after_opener.extend(("-in_err-found" + suffix, "-in-Some" + suffix))
        entered = "(λ away. absurd (away (grind only (known.at.ensures.value, known.if-not-at.is))))"
        cases = dict.fromkeys(paths_after_opener, entered)
        cases["-then-not-at"] = "(λ _. grind default_tactic)"
        link(name, result, result.lower() + "_model", cases)
