import re


def shared(original, specialized):
    for start, stop in (
        ("def isLetter", "def nodeValues"),
        ("def enclosingRawLoop", "def isSome'"),
        ("structure PairScan", "def textPieces"),
    ):
        block = original[original.index(start):original.index(stop)]
        if block != specialized[specialized.index(start):specialized.index(stop)]:
            raise ValueError(f"expected shared action definitions from {start} through {stop}")
        names = re.findall(r"^(?:def|structure) (\w+)", block, re.M)
        specialized = specialized.replace(block, f"open Spec ({' '.join(names)})\n\n")
    return specialized


def agreement(original, specialized, reference):
    source = shared(original, specialized)
    declarations = source[source.index("@[match_pattern] abbrev NodeList.ofList"):
                          source.index("theorem Rule.advances_body")]
    grammar = source[source.index("def pythonGrammar"):source.index("def fuelBound")]
    parse = source[source.index("def isSignificant"):source.index("end Spec")]
    model = "\n".join((
        "namespace Iso", "open Spec (Tok Rule)", "open seedbed_python",
        declarations, grammar, parse, "end Iso", "",
    ))
    values = (reference / "ActionValue.lean.in").read_text()
    return "\n".join((model, values))
