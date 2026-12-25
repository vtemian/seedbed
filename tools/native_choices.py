import port_runtime

RULES = (
    ("parser/import", "parse_import_from", ("import_from_module", "import_from_dots")),
    ("parser/statement", "parse_import_stmt", ("parse_import_name", "parse_import_from")),
)

KEYWORDS = ("return", "import", "raise", "pass", "del", "yield", "assert", "break", "continue", "global", "nonlocal")

HEADER = """from Prim.Native.Nat use ℕ
use Rattle.seedbed_python.types as rt
from Rattle.seedbed_python.specs.Actions use NativeStep
from RattleGenerated.Prelude use List
use ml.SeedbedPython.FunsPart023 as impl
use ml.Proofs.Parser.TotalB as equations
from Rattle.seedbed_python.specs.ChildNode use Exact
from Rattle.seedbed_python.specs.Ordered use Evidence, Plan, leaf, alt, depth, prove
"""


def words(source):
    return [word for word, _, _ in port_runtime.tokens(source)]


def check_body(source, name, children, *, extra=""):
    head = f"fn {name}("
    if source.count(head) != 1:
        raise ValueError(f"expected exactly one definition of {name}")
    body = source.split(head, 1)[1].split("{", 1)[1]
    end = port_runtime.after_brace(port_runtime.tokens(body))
    expected = words("let budget = descend(state, pos, budget)?;")
    for child in children[:-1]:
        expected.extend(words(f"""let found = {child}(source, state, pos, budget)?;
            if let Some(hit) = found {{ return Ok(Some(hit)); }}"""))
    expected.extend(words(f"{children[-1]}(source, state, pos, budget{extra})"))
    if words(body[:end - 1]) != expected:
        raise ValueError(f"{name} does not match the ordered calls to {', '.join(children)}")


def plan(children, prefix="impl."):
    term = f"leaf {prefix}{children[-1]}"
    for child in reversed(children[:-1]):
        term = f"alt {prefix}{child} ({term})"
    return f"depth ({term})"


def ordered(children, choice, last):
    result = {"": last}
    for index in reversed(range(len(children) - 1)):
        child = children[index]
        cases = choice(child, "")
        del cases[""]
        suffix = f"-{index + 1}" if index else ""
        if index:
            hit = "-found" if index == 1 else f"-found-{index}"
            cases["-in-Some"] = cases["-in-Some"].replace("known.in-Some.", f"known.in-Some{hit}.")
            cases["-in_err-found"] = cases["-in_err-found"].replace("known.in_err-found.", f"known.in_err-found{suffix}.")
        result = {key + suffix: term for key, term in cases.items()} | {
            key: choice(child, term)[""] for key, term in result.items()
        }
    return result


def evidence(children, choice):
    return descending(ordered(children, choice, f"known.{children[-1]}.ensures.model"))


def descending(result):
    return {"-in_err-budget": "(grind default_tactic)"} | {
        key: f"""(grind default_tactic, λ _. (known.in_ok-budget.field-0,
        grind default_tactic, {term}))""" for key, term in result.items()
    }


def compound_evidence(arms):
    evidence = {"-in_err-budget": "(grind default_tactic)"}
    frames = []
    prefix = "(grind default_tactic, λ deep skip missing."
    calls = []
    for i, fn in enumerate(arms):
        test = f"skip.{i}"
        if frames:
            test = f"(grind only ({test}, {', '.join(frames)}))"
        branch = f"known.{fn}-found.ensures"
        call = f"{branch}.model {test}"
        suffix = f"-{i + 1}" if i else ""
        hit = "" if i == 0 else "-found" if i == 1 else f"-found-{i}"
        for key, facts in (("-in_err-found", f"known.in_err-found{suffix}.is"),
                           ("-in-Some", f"known.in_ok-found{suffix}.is, known.in-Some{hit}.is")):
            evidence[key + suffix] = f"{prefix}\n        absurd (grind only (({call}).1.0, {facts})))"
        calls.append(f"let a{i} = {call} in")
        frames.append(f"{branch}.frame.0")
    calls.append("let last = known.parse_match_stmt.ensures.model (λ room. "
                 f"grind only (missing (grind default_tactic), {', '.join(frames)})) in")
    proof = "last.0"
    for i, fn in reversed(list(enumerate(arms))):
        proof = f"(known.borrow-{fn}.new, known.{fn}-found.result, a{i}.0, inr (inr (a{i}.1.0,\n        {proof})))"
    states = ", ".join(f"a{i}.1.1" for i in range(len(arms)))
    lets = "\n        ".join(calls)
    evidence[""] = f"""{prefix}
        {lets}
        (known.in_ok-budget.field-0, grind default_tactic, {proof},
         λ room. grind only (last.1 room, {states})))"""
    return evidence


def attach(target, paths, signature, choice):
    specs = HEADER
    for file, name, children in RULES:
        source = (target / f"src/{file}.rt").read_text()
        check_body(port_runtime.erase(file, source), name, children)
        facts = evidence(children, choice)
        specs += f"""
abbrev pub {name} : Evidence
{name} = Exact impl.{name}

abbrev {name}-plan : Plan
{name}-plan = {plan(children)}

pub {name}_model : (xs : List ℕ) (old new : rt.parser-Parser) (i d : ℕ) (r : NativeStep) →
    {name}-plan.1 xs old new i d r → {name} xs old new i d r
{name}_model = prove impl.{name} {name}-plan (λ k src s p d. equations.{name}-eq_def src s p d k)
"""
        paths(target, file, name, signature(name), "OrderedCalls", name, name + "_model",
              tuple(k for k in facts if k), ("source.now", "state.old", "state.new", "pos", "budget"),
              recursive=True, evidence=facts)
    (target / "specs/OrderedCalls.antt").write_text(specs)
