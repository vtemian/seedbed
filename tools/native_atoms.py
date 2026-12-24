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
        result = f"""inl ({present}, elim ready [
                | inl basic ↦ elim (basic ({hint})) [
                    | inl cached ↦ known.parse_strings.ensures.lookup cached
                    | inr plain ↦ known.parse_strings.ensures.strings (λ n budget fresh blocked. elim plain [
                        | inl isolated ↦ absurd (blocked isolated)
                        | inr run ↦ inl (λ _. run.0, λ _. run.1)
                      ])
                  ]
                | inr full ↦ known.parse_strings.ensures.strings (full ({hint}))
              ])"""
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


def literal_strings(target, paths, args):
    facts = strings()
    paths(target, "parser/pattern", "literal_strings", signature("literal_strings"), "StringEntry",
          "Literal", "literal_strings_model", tuple(k for k in facts if k), args,
          recursive=True, evidence=facts, label="gate")


def guards(target, paths, args):
    def link(name, model, proof, facts, module="AtomGate"):
        paths(target, "parser/expression", name, signature(name), module, model, proof,
              tuple(k for k in facts if k), args, recursive=True, evidence=facts, label="gate")

    link("atom_strings", "Atom", "atom_strings_model", strings(), "StringEntry")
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


def atom(target, paths, header, args, choice, *, display=False):
    def token(n, rest):
        suffix = f"-{n}" if n > 1 else ""
        at = f"known.at{suffix}.ensures"
        test = f"known.if-at{suffix}.is"
        seen = f"grind only ({at}.value, {test})"
        inside = f"{at}.bound {test}"
        if n == 1:
            built = f"(known.add_name-node.result, {inside}, known.add_name-node.ensures.model, grind default_tactic)"
        else:
            function = {2: "add_constant", 3: "add_constant-then-at", 4: "add_constant-then-at-2",
                        5: "add_number", 6: "add_constant-then-at-3"}[n]
            built = f"({inside}, known.{function}.ensures.model)"
        hit = f"inl ({seen}, {built})"
        result = {"-then-at" + suffix: hit}
        if n == 1:
            result["-in_err-node"] = hit
        return result | {key: f"inr ({seen},\n        {term})" for key, term in rest.items()}

    children = ("atom_strings", "atom_parenthesized", "atom_bracketed", "atom_braced")

    def attempt(n, rest):
        needed = "ready.0" if display else "(inl ready.0)"
        if n:
            frames = ", ".join(f"known.{name}-found.ensures.frame.0" for name in children[:n])
            needed = f"(grind only (ready.{n}, {frames}))"
        child = children[n]
        proof = f"known.{child}-found.ensures.gate {needed}"
        if display and n:
            mid = f"known.borrow-{children[n - 1]}.new"
            proof = f"known.{child}-found.ensures.display (ready.{n} {mid} (grind only ({frames})))"
        suffix = f"-{n + 1}" if n else ""
        hit = ("-found" if n == 1 else f"-found-{n}") if n else ""
        cases = choice(child, "", proof)
        del cases[""]
        return {key + suffix: term.replace("known.in-Some.", f"known.in-Some{hit}.")
                .replace("known.in_err-found.", f"known.in_err-found{suffix}.")
                for key, term in cases.items()} | {
                    key: choice(child, term, proof)[""] for key, term in rest.items()}

    cases = token(6, {"": "(grind default_tactic)"})
    for n in (3, 2, 1):
        cases = attempt(n, cases)
    cases = attempt(0, token(5, cases))
    for n in (4, 3, 2, 1):
        cases = token(n, cases)
    facts = {"-in_err-budget": "(λ _. grind default_tactic)"}
    for key, term in cases.items():
        facts[key] = f"""(λ ok. (grind default_tactic, λ _.
        let ready = ok known.in_ok-budget.field-0 (grind default_tactic) in
        (known.in_ok-budget.field-0, grind default_tactic, {term})))"""
    module, proof, label = ("DisplayChoice", "display_atom", "display") if display else ("Atom", "parse_atom_model", "atom")
    paths(target, "parser/expression", "parse_atom", header("parse_atom"), module, "Atom", proof,
          tuple(k for k in facts if k), args, recursive=True, evidence=facts, label=label)
