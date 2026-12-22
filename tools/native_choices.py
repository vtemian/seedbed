import port_runtime

RULES = (
    ("parser/import", "parse_import_from", ("import_from_module", "import_from_dots")),
    ("parser/statement", "parse_import_stmt", ("parse_import_name", "parse_import_from")),
)

HEADER = """from Prim.Native.Nat use ℕ
use Rattle.seedbed_python.types as rt
from Rattle.seedbed_python.specs.Actions use NativeStep
from RattleGenerated.Prelude use List
use ml.SeedbedPython.FunsPart024 as impl
use ml.Proofs.Parser.TotalB as equations
from Rattle.seedbed_python.specs.ChildNode use Exact
from Rattle.seedbed_python.specs.Ordered use Evidence, Plan, leaf, alt, depth, prove
"""


def words(source):
    return [word for word, _, _ in port_runtime.tokens(source)]


def check_body(source, name, children):
    head = f"fn {name}("
    if source.count(head) != 1:
        raise ValueError(f"expected exactly one definition of {name}")
    body = source.split(head, 1)[1].split("{", 1)[1]
    end = port_runtime.after_brace(port_runtime.tokens(body))
    expected = words("let budget = descend(state, pos, budget)?;")
    for child in children[:-1]:
        expected.extend(words(f"""let found = {child}(source, state, pos, budget)?;
            if let Some(hit) = found {{ return Ok(Some(hit)); }}"""))
    expected.extend(words(f"{children[-1]}(source, state, pos, budget)"))
    if words(body[:end - 1]) != expected:
        raise ValueError(f"{name} does not match the ordered calls to {', '.join(children)}")


def plan(children):
    term = f"leaf impl.{children[-1]}"
    for child in reversed(children[:-1]):
        term = f"alt impl.{child} ({term})"
    return f"depth ({term})"


def evidence(children, choice):
    result = {"": f"known.{children[-1]}.ensures.model"}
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
    return descending(result)


def descending(result):
    return {"-in_err-budget": "(grind default_tactic)"} | {
        key: f"""(grind default_tactic, λ _. (known.in_ok-budget.field-0,
        grind default_tactic, {term}))""" for key, term in result.items()
    }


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
