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


INPUTS = {
    "PTree Value": ("Spec.PTree Spec.Value", "tree value"),
    "List (PTree Value)": ("List (Spec.PTree Spec.Value)", "List.map (tree value)"),
    "Node": ("Spec.Node", "encode"),
    "List (Option Node)": ("List (Option Spec.Node)", "List.map (Option.map encode)"),
}
PAIR = "Prod.map encode (Option.map encode)"
OUTPUTS = {
    "Value": "value",
    "Option Node": "Option.map encode",
    "List Node": "List.map encode",
    "List (Option Node)": "List.map (Option.map encode)",
    "Option (Option Node)": "Option.map (Option.map encode)",
    "Option (List Node)": "Option.map (List.map encode)",
    "Option (Node × Option Node)": f"Option.map ({PAIR})",
    "List (Node × Option Node)": f"List.map ({PAIR})",
    "Option Node × List (Node × Option Node) × Option Node":
        f"Prod.map (Option.map encode) (Prod.map (List.map ({PAIR})) (Option.map encode))",
    "Option (List Node × List Node)": "Option.map (Prod.map (List.map encode) (List.map encode))",
}


def automatic(name, source, known):
    header, *cases = source.split("\n  | ")
    signature = re.fullmatch(r"def \S+((?: \([^()]+\))*) : (.+?) → (.*)", " ".join(header.split()))
    if not signature or not cases:
        raise ValueError(f"unrecognized action {name}")
    params, arg, result = signature.groups()
    args = "".join(" " + a for a in re.findall(r"\((\w+) :", params))
    old, convert = INPUTS[arg]
    rhs = f"Spec.{name}{args} x"
    if result in OUTPUTS:
        rhs = f"{OUTPUTS[result]} ({rhs})"
    recursive = re.search(rf"\b{name}\b", source[len(header):])
    tactic = "fun_induction" if recursive else "fun_cases"
    lines = [
        f"theorem {name}_eq{params} (x : {old}) :",
        f"    {name}{args} ({convert} x) = {rhs} := by",
        f"  {tactic} Spec.{name}{args} x",
    ]
    used = set(re.findall(r"[\w.']+", source))
    rules = [("← " if n in ("argumentsNode", "keywordArgs") else "") + n + "_eq"
             for n in known if n in used]
    if name in ("lambdefAction", "paramsOf"):
        rules.extend(("extra_iso", "encodeList", "encodeOpts", "encodeOpt"))
    if name in ("globalStmtAction", "nonlocalStmtAction"):
        rules.append("List.length_map")
    if name == "augassignAction":
        rules.append("augassignOperators_eq")
    for number, case in enumerate(cases, 1):
        count = max(1, len(re.findall(r"^    \| ", case, re.M)))
        lines.extend([f"  · isoBranch {name}.eq_{number} [{', '.join(rules)}]"] * count)
    return "\n".join(lines)


def helpers(source, reference):
    manual = {}
    text = (reference / "ActionCases.lean.in").read_text()
    text += "\n" + (reference / "ActionStrings.lean.in").read_text()
    for block in re.split(r"(?m)(?=^theorem )", text):
        if block.strip():
            manual[block.split()[1].removesuffix("_eq")] = block.strip()
    manual["textPieces"] += "\n\n" + manual.pop("mapped_items")
    proofs = {}
    for block in re.split(r"\n(?=def |structure )", source):
        if not block.startswith("def "):
            continue
        name = block.split()[1]
        if name in ("after", "augassignOperators"):
            continue
        proofs[name] = manual.get(name) or automatic(name, block, proofs)
    return "\n\n".join(proofs.values())


def dispatch(source):
    spine = source[source.index("def spineAction"):source.index("theorem Rule.advances_body")]
    lines = ["""theorem spine_eq (src toks r p q t) :
    spineAction src toks r p q (tree value t) = value (Spec.spineAction src toks r p q t) := by
  unfold spineAction Spec.spineAction
  rw [extra_iso]
  let sp := Spec.extra toks p q
  cases r with"""]
    for row in re.sub(r"=>\n +", "=> ", spine).split("\n  | ")[1:]:
        patterns, rhs = row.strip().split(" => ")
        name, _, args = rhs.partition(" ")
        proof = "rfl" if name == ".none" else f"exact {name}_eq {args}"
        for pattern in patterns.split(" | "):
            lines.append(f"  | {pattern.removeprefix('.')} => {proof}")
    return "\n".join(lines)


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
    cases = helpers(source[source.index("def nodesOf"):source.index("def spineAction")], reference)
    final = (reference / "ParseFile.lean.in").read_text()
    return "\n".join((
        model, values, "namespace Iso", "open Spec (Tok Rule)", "open NodeIso", cases,
        "", dispatch(source), "", final, "end Iso", "",
    ))


def check_model(original, source):
    def common(start, stop):
        part = original[original.index(start):original.index(stop)]
        if part != source[source.index(start):source.index(stop)]:
            raise ValueError(f"expected shared check definitions from {start} through {stop}")

    common("inductive CheckError", "def isDocstring")
    common("def mixedBytes", "def futureFeature")
    common("instance (src : List Nat) (toks", "instance (src : List Nat) (n")
    return "\n".join((
        "namespace Iso", "open Spec (CheckError Tok mixedBytes conversion escape intTooLong)",
        "namespace Check", "open Spec.Check (featureNameOk textIs wordBytes byteAt)",
        source[source.index("def isDocstring"):source.index("def mixedBytes")],
        source[source.index("def futureFeature"):source.index("instance (src : List Nat) (toks")],
        source[source.index("instance (src : List Nat) (n"):source.index("end Spec")],
        "end Iso", "",
    ))
