import re

import port_actions

SPECS = ("Peg", "PegLemmas", "Grammar", "Phase1", "Actions", "ConstantName", "FutureName", "UnicodeName", "Checks",
         "Lexical.SourceCharacter")
NUMBER_PROOFS = ("Spec", "Cursor", "Number")
MODULES = [f"Spec.{name}" for name in SPECS] + ["Proofs.Grammar"]
MODULES.extend(f"Proofs.{name}" for name in NUMBER_PROOFS)
PARSER = (
    "SeedPos MemoCode MemoLayout MemoRow MemoDirect MemoRead MemoExtra MemoWrite Basic Helpers Bridge Pass Step "
    "Memo FirstRound Factor Assign StopGrowth Grow Binary BinaryRound Chain Memoised "
    "BinaryLoop FastBinary Sum Term Shift Bitwise AssignmentBoundary ExprStart DelCtx "
    "Prefix Inversion Power Cond Lookahead Ahead TokenAlt AtomActions AtomProds Atom "
    "PrimaryExpression Expression ListContent Repeat BoolOp StarExpressions Gather Gather2 Gather3 Gather4"
).split()
MODULES.extend(f"Proofs.Parser.{name}" for name in PARSER)


def list_code(name, param, item, pack="x", unpack="x"):
    implicit = f" {{{param}}}" if param else ""
    target = f"({name} {param})" if param else name
    return f"""@[match_pattern] abbrev {name}.ofList{implicit} : List {item} → {target}
  | [] => .nil
  | x :: xs => .cons {pack} (ofList xs)

def {name}.toList{implicit} : {target} → List {item}
  | .nil => []
  | .cons x xs => {unpack} :: xs.toList

@[simp] theorem {name}.decode_encode{implicit} (xs : List {item}) : (ofList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [toList, ih]

@[simp] theorem {name}.encode_decode{implicit} (xs : {target}) : ofList xs.toList = xs :=
  match xs with
  | .nil => rfl
  | .cons x rest => by simp [toList, ofList, encode_decode rest]
termination_by structural xs

@[simp] theorem {name}.ofList.injEq{implicit} (xs ys : List {item}) :
    (ofList xs = ofList ys) = (xs = ys) := by
  apply propext
  constructor
  · intro h
    simpa using congrArg toList h
  · exact congrArg ofList

instance{implicit} : Coe {target} (List {item}) := ⟨{name}.toList⟩
"""


def option_code(name, param, item):
    implicit = f" {{{param}}}" if param else ""
    target = f"({name} {param})" if param else name
    return f"""@[match_pattern] abbrev {name}.ofOption{implicit} : Option {item} → {target}
  | Option.none => .none
  | Option.some x => .some x

def {name}.toOption{implicit} : {target} → Option {item}
  | .none => Option.none
  | .some x => Option.some x

@[simp] theorem {name}.decode_encode{implicit} (x : Option {item}) :
    (ofOption x).toOption = x := by cases x <;> rfl

@[simp] theorem {name}.encode_decode{implicit} (x : {target}) :
    ofOption x.toOption = x := by cases x <;> rfl

instance{implicit} : Coe {target} (Option {item}) := ⟨{name}.toOption⟩
"""


def nested_types(name, param):
    item = f"({name} {param})" if param else name
    yield f"List {item}", "List", [("nil", []), ("cons", ["", "List"])]
    if name != "Peg":
        yield f"Option {item}", "Opt", [("none", []), ("some", [""])]
    if name == "Node":
        yield "List (Option Node)", "Opts", [("nil", []), ("cons", ["Opt", "Opts"])]


def nested_code(name, param, nested):
    headers, helpers = [], []
    args = f" ({param} : Type)" if param else ""
    for original, suffix, cases in nested:
        target = name + suffix
        header = f"inductive {target}{args} where"
        for case, fields in cases:
            header += f"\n  | {case}"
            for variable, kind in zip(("x", "xs"), fields):
                header += f" ({variable} : {name}{kind}{(' ' + param) if param else ''})"
        headers.append(header)
        item = original.split(" ", 1)[1]
        if suffix == "Opt":
            helpers.append(option_code(target, param, item))
        elif suffix == "Opts":
            helpers.append(list_code(target, param, item, "(NodeOpt.ofOption x)", "x.toOption"))
        else:
            helpers.append(list_code(target, param, item))
    return headers, helpers


def specialize(source, name, param):
    start = source.index(f"inductive {name} ")
    stop = source.index("\n\n", start)
    head, *rows = source[start:stop].split("\n  | ")
    nested = list(nested_types(name, param))
    headers, helpers = nested_code(name, param, nested)
    if name == "Peg":
        helpers.append("instance {R} : Coe (List (Peg R)) (PegList R) := ⟨PegList.ofList⟩\n")
    args = f" {param}" if param else ""
    types = {original: suffix for original, suffix, _ in nested}
    types[name + args] = ""
    constructors, fields = [], []
    for row in rows:
        case, _, params = " ".join(row.split()).partition(" ")
        groups = re.findall(r"\(([^:]+) : ([^()]*(?:\([^)]+\))?)\)", params)
        if " ".join(f"({v} : {t})" for v, t in groups) != params:
            raise ValueError(f"unrecognized fields in {row}")
        values = [(v, types.get(t)) for vs, t in groups for v in vs.split()]
        raw = "raw" + case[0].upper() + case[1:] if any(k for _, k in values) else case
        constructors.append((case, raw, [kind for _, kind in values]))
        if raw == case:
            fields.append(row)
            continue
        decl = params
        for original, suffix, _ in nested:
            decl = decl.replace(f" : {original})", f" : {name}{suffix}{args})")
        fields.append(f"{raw} {decl}")
        terms = []
        for variable, kind in values:
            convert = "ofOption" if kind == "Opt" else "ofList"
            terms.append(f"({name}{kind}.{convert} {variable})" if kind else variable)
        implicit = f" {{{param}}}" if param else ""
        keyword = "def" if name == "Peg" else "abbrev"
        helpers.append(
            f"@[match_pattern] {keyword} {name}.{case}{implicit} {params} :=\n"
            f"  {name}.{raw} {' '.join(terms)}\n"
        )
        if name == "PTree" and case in ("seq", "list"):
            helpers.append(f"""theorem PTree.{case}.injEq {{V}} (xs ys : List (PTree V)) :
    (PTree.{case} xs = PTree.{case} ys) = (xs = ys) := by
  apply propext
  constructor
  · intro h
    exact Eq.mp (PTreeList.ofList.injEq xs ys) (PTree.{raw}.inj h)
  · exact congrArg PTree.{case}
""")
    data = "\n\n".join(["mutual", "\n  | ".join([head, *fields]), *headers, "end"])
    families = [(name + args, "", constructors)]
    for original, suffix, cases in nested:
        families.append((original, suffix, [(c, c, fs) for c, fs in cases]))
    rewritten = source[:start] + data + "\n\n" + "\n".join(helpers) + source[stop:]
    return rewritten, data, families


def conversion(name, param, families, reverse, theorem):
    fn, inv = ("decode", "encode") if reverse else ("encode", "decode")
    title = inv + "_" + fn if theorem else fn
    params = f" {{{param} : Type}}" if param else ""
    lines = ["mutual", ""]
    for old, suffix, cases in families:
        src = old.replace(name, "Spec." + name)
        out = name + suffix + (f" {param}" if param else "")
        if reverse:
            src, out = out, src
        if theorem:
            stmt = (
                f"theorem {title}{suffix}{params} (x : {src}) : {inv}{suffix} ({fn}{suffix} x) = x"
            )
        else:
            stmt = f"def {fn}{suffix}{params} (x : {src}) : {out}"
        lines.extend([stmt + " :=", "  match x with"])
        for case, raw, fields in cases:
            left, right = (raw, case) if reverse else (case, raw)
            vs = [f"v{i}" for i in range(len(fields))]
            lhs = " ".join(["." + left, *vs])
            if theorem:
                deps = [f"{title}{s} {v}" for s, v in zip(fields, vs) if s is not None]
                lemmas = ", ".join([fn + suffix, inv + suffix, *deps])
                rhs = f"by simp only [{lemmas}]" if deps else "rfl"
            else:
                args = [f"({fn}{s} {v})" if s is not None else v for s, v in zip(fields, vs)]
                rhs = " ".join(["." + right, *args])
            lines.append(f"  | {lhs} => {rhs}")
        lines.extend(["termination_by structural x", ""])
    return "\n".join(lines + ["end", ""])


def peg_cases(source):
    for case, param in (("seq", "items"), ("choice", "alts")):
        source = source.replace(f"| .{case} {param} =>", f"| .raw{case.title()} {param} =>")
        source = source.replace(f"({param} : List (Peg R))", f"({param} : PegList R)")
    return re.sub(
        r"(match (?:items|alts) with\n  \| )\[\]( => [^\n]*\n  \| )([ae]) :: rest =>",
        r"\1.nil\2.cons \3 rest =>",
        source,
    )


def patterns(source, raw):
    lines = []
    for line in source.splitlines():
        if line.lstrip().startswith("|"):
            lhs, sep, rhs = line.partition("=>")
            if sep:
                lhs = re.sub(r"\.(\w+)(?= \S)", lambda m: "." + raw.get(m[1], m[1]), lhs)
                if ".rawList items" in lhs:
                    rhs = rhs.replace("items.length", "items.toList.length")
                if ".rawExt " in lhs:
                    rhs = rhs.replace("++ vs", "++ vs.toList")
                line = lhs + sep + rhs
        lines.append(line)
    return "\n".join(lines) + "\n"


def checks(source, raw):
    before, mid = source.split("def isFutureFrom")
    mid, after = mid.split("end Check")
    mid = patterns(mid, raw)
    for old, new in [
        ("names.any", "names.toList.any"),
        ("body.drop", "body.toList.drop"),
        ("keys.any", "keys.toList.any"),
        ("rawMatchAs (some", "rawMatchAs (.some"),
        ("(src : List Nat) : List Node → Bool", "(src : List Nat) : NodeList → Bool"),
        ("| [] => false", "| .nil => false"),
        ("| n :: ns =>", "| .cons n ns =>"),
    ]:
        mid = mid.replace(old, new)
    return before + "def isFutureFrom" + mid + "end Check" + after


def peg_analysis(source):
    source = re.sub(r"\bList (?:E|Peg)\b", "Spec.PegList Spec.Rule", source)
    for case in ("seq", "choice"):
        source = source.replace(f"{case} es =>", f"raw{case.title()} es =>")
        source = source.replace(f"{case} es |", f"raw{case.title()} es |")
    return (
        source.replace("| .seq (a :: _)", "| .rawSeq (.cons a _)")
        .replace("| [] =>", "| .nil =>")
        .replace("| e :: tail =>", "| .cons e tail =>")
    )


def parser_proof(lean, name):
    source = (lean / "Proofs" / "Parser" / f"{name}.lean").read_text()
    if name in ("AssignmentBoundary", "ExprStart"):
        return peg_analysis(source)
    if name == "SeedPos":
        return peg_cases(source)
    if name == "Binary":
        return (
            source.replace("rest : List (Spec.Peg R)", "rest : Spec.PegList R")
            .replace("seeds (a :: rest)", "seeds (.cons a rest)")
            .replace("hbody, Spec.exec, execChoice_chain",
                     "hbody, Spec.Peg.choice, Spec.exec, execChoice_chain")
        )
    if name == "Ahead":
        return source.replace("call seeds [] i p", "call seeds .nil i p")
    if name == "Gather":
        return (
            source.replace("| .ok (.list a) q =>", "| .ok (.rawList a) q =>")
            .replace("pre ++ a.map gUnwrap", "pre ++ a.toList.map gUnwrap")
            .replace("rw [this, hn n kk hn' hk]\n  rfl", "rw [this, hn n kk hn' hk]\n  simp [gList]")
        )
    return source


def grammar(lean):
    modules = {m: (lean.joinpath("Spec", *m.split(".")).with_suffix(".lean")).read_text() for m in SPECS}
    iso = ["import Spec.Checks", "", "namespace Iso", ""]
    for sym in (
        "TokenKind",
        "Span",
        "Constant",
        "Operator",
        "UnaryOperator",
        "CmpOperator",
        "BoolOperator",
        "ExprContext",
    ):
        iso.append(f"abbrev {sym} := Spec.{sym}")
    proofs = []
    for name, param in (("Peg", "R"), ("PTree", "V"), ("Node", "")):
        module = "Actions" if name == "Node" else "Peg"
        source, data, families = specialize(modules[module], name, param)
        modules[module] = source
        if name == "Node":
            raw = {case: internal for case, internal, _ in families[0][2] if case != internal}
            actions = source.replace(".opt _", ".rawOpt _")
            cases = ("list", "ext", "functionDef", "asyncFunctionDef", "classDef")
            modules["Actions"] = patterns(actions, {c: raw[c] for c in cases})
            modules["Checks"] = checks(modules["Checks"], raw)
            proofs.extend(["", data])
        proofs.extend(["", f"namespace {name}Iso", ""])
        for theorem in (False, True):
            for reverse in (False, True):
                proofs.append(conversion(name, param, families, reverse, theorem))
        proofs.append(f"end {name}Iso")
    modules["PegLemmas"] = peg_cases(modules["PegLemmas"])
    decls, bodies = modules["Peg"].split("def Peg.never")
    modules["Peg"] = decls + "def Peg.never" + peg_cases(bodies)
    result = {f"Spec.{name}": text for name, text in modules.items()}
    result["Proofs.Grammar"] = peg_cases((lean / "Proofs/Grammar.lean").read_text())
    for name in NUMBER_PROOFS:
        result[f"Proofs.{name}"] = (lean / f"Proofs/{name}.lean").read_text()
    for name in PARSER:
        result[f"Proofs.Parser.{name}"] = parser_proof(lean, name)
    peg, rules = modules["Peg"], modules["Grammar"]
    semantics = peg[peg.index("mutual\n\ninductive Peg"):peg.index("end Spec")]
    grammar_rules = rules[rules.index("namespace Body"):rules.index("def Rule.memoised")]
    iso.extend(["", "open Spec (Tok Rule)", "", semantics, grammar_rules])
    model = "\n".join(iso + proofs + ["", "end Iso", ""])
    reference = lean.parent / "rattle/python/reference"
    evaluator = (reference / "Evaluator.lean.in").read_text()
    original = (lean / "Spec/Actions.lean").read_text()
    actions = port_actions.agreement(original, modules["Actions"], reference)
    check_source = (lean / "Spec/Checks.lean").read_text()
    check_model = port_actions.check_model(check_source, modules["Checks"])
    checked = (reference / "CheckedFile.lean.in").read_text()
    return result, "\n".join((model, evaluator, actions, check_model, checked))
