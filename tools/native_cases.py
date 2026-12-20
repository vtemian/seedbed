import re

import link_rattle as link
import native_types

FUNCTIONS = {
    "parser": ("separator",),
    "parser/expression": (
        "bool_separator", "unary_token", "unary_operator",
        "compare_first_token", "compare_second_token", "compare_operator",
    ),
    "parser/pattern": ("complex_token", "complex_operator", "singleton_token", "singleton_kind"),
}

PRELUDE = """from ml.Init.Prelude use Option-coded, Option-none-con, Option-some-con
use ml.SeedbedPython.Types as model
use ml.SeedbedPython.FunsPart001 as impl
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
from Rattle.seedbed_python.specs.Results use Agrees, Returns, transport
from std.Option use Option, some, none
from std.Path use refl, ◌≡◌
"""


def enums(lean, records):
    data = {r["lean"]: r for r in records if r["kind"] == "data"}
    result = {}
    for key, record, fields in native_types.source_types(lean):
        if record or any(args for _, args in fields):
            continue
        row = data["seedbed_python." + key]
        if not row["sig"].startswith("pub data "):
            continue
        label = key.split(".")[-1]
        constructors = re.findall(r"^  (\S+) :", row["sig"], re.M)
        names = {field: ctor for (field, _), ctor in zip(fields, constructors, strict=True)}
        result.setdefault(label, []).append((key.replace(".", "-"), row["name"], names))
    return result


def token_kinds(lean, records):
    (_, _, names), = enums(lean, records)["TokenKind"]
    body, = (r["body"] for r in records if r["name"] == "TokenKind-read_discriminant")
    arms = re.findall(r"(TokenKind-\S+-con)\s+↦\s+Isize-of_int\s+\(ℤ\.of_nat\s+(\d+)\)\s+([\w-]+)", body)
    if [(name, int(i)) for name, i, _ in arms] != [(name, i) for i, name in enumerate(names.values())]:
        raise ValueError("unexpected token discriminants")
    lines = ["""from Prim.Native.Nat use ℕ
from ml.Aeneas.Std.Scalar.Core use IScalar, IScalarTy-Isize-con, IScalar-val, IScalar-of_int_val_eq, IScalar-bound_suffices
from ml.Base.Int use ℤ
from ml.Init.Data.Int.Basic use Int-to_nat
use ml.SeedbedPython.Types as model
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
from std.Path use ap, refl, ◌≡◌

abbrev pub number : IScalar IScalarTy-Isize-con → ℕ
number d = Int-to_nat (IScalar-val {ty = IScalarTy-Isize-con} d)

pub index : (k : model.TokenKind) → number (model.TokenKind-read_discriminant k) ≡ model.TokenKind-ctor_idx k"""]
    for name, i, bound in arms:
        lines.append(f"index model.{name} = ap Int-to_nat (IScalar-of_int_val_eq (ℤ.of_nat {i}) IScalarTy-Isize-con "
                     f"(IScalar-bound_suffices IScalarTy-Isize-con (ℤ.of_nat {i}) model.{bound}))")
    lines.append("\nabbrev pub unproject : rt.token-TokenKind → model.TokenKind")
    lines.extend(f"unproject rt.token-TokenKind.{name} = model.{tag}" for name, tag in names.items())
    lines.append("\npub undo : (k : model.TokenKind) → unproject (project.token-TokenKind k) ≡ k")
    lines.extend(f"undo model.{tag} = refl" for tag in names.values())
    return "\n".join(lines) + "\n"


def mapping(body, source, inputs, target, outputs, optional):
    cases = {}
    for arm in body.strip().removesuffix(",").split(","):
        patterns, value = (part.strip() for part in arm.split("=>"))
        if optional and value == "None":
            name = None
        else:
            expr = rf"{target}::(\w+)"
            match = re.fullmatch(rf"Some\({expr}\)" if optional else expr, value)
            if not match or match[1] not in outputs:
                raise ValueError(f"unknown result {value}")
            name = match[1]
        for pattern in patterns.split("|"):
            match = re.fullmatch(rf"{source}::(\w+)", pattern.strip())
            if not match or match[1] not in inputs or match[1] in cases:
                raise ValueError(f"unexpected pattern {pattern}")
            cases[match[1]] = name
    if set(cases) != set(inputs):
        raise ValueError(f"missing cases of {source}")
    return cases


def proof(name, op, types, source, target, optional, body):
    (i, model_i, inputs), = types[source]
    (o, model_o, outputs), = types[target]
    cases = mapping(body, source, inputs, target, outputs, optional)
    native = f"rt.{o}"
    code = f"model.{model_o}-coded"
    view = f"project.{o}"
    if optional:
        native = f"Option {native}"
        code = f"(Option-coded ⦃cα = {code}⦄)"
        view = f"(project.optional {view})"
    params = f"{code} project.{i} {view} impl.{op}"
    yield f"abbrev pub expected-{name} : rt.{i} → {native}"
    for arg, value in cases.items():
        result = f"rt.{o}.{value}"
        if optional:
            result = "none" if value is None else f"some {result}"
        yield f"expected-{name} rt.{i}.{arg} = {result}"
    yield f"""
abbrev pub Model-{name} : rt.{i} → {native} → Type 0
Model-{name} = Agrees {params}

case-{name} : (m : model.{model_i}) →
    Returns {code} {view} (impl.{op} m) (expected-{name} (project.{i} m))"""
    for arg, value in cases.items():
        result = "Option-none-con" if value is None else "model." + outputs[value]
        if optional and value is not None:
            result = "Option-some-con " + result
        yield f"case-{name} model.{inputs[arg]} = ({result}, refl, refl)"
    yield f"""
pub link-{name} : (x : rt.{i}) (y : {native}) → y ≡ expected-{name} x → Model-{name} x y
link-{name} = transport {params} expected-{name} case-{name}
"""


def attach(target, lean, records, definitions):
    types = enums(lean, records)
    ops = {r["lean"]: r["name"] for r in definitions if r["kind"] == "def"}
    module = "Rattle.seedbed_python.specs.Cases"
    blocks = [PRELUDE]
    lib = target / "proofs/Lib.antt"
    text = lib.read_text()
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(text, needs, f"use {module} as cases\n{needs}")
    for file, functions in FUNCTIONS.items():
        path = target / f"src/{file}.rt"
        src = path.read_text()
        anchor = re.search("^use ", src, re.M).start()
        src = src[:anchor] + f"ghost {{ use {module} as cases }};\n\n" + src[anchor:]
        for name in functions:
            signature = rf"^#\[total\]\nfn {name}\((\w+): (\w+)\) -> (Option<\w+>|\w+)"
            body = r" \{\n    match \1 \{\n([^{}]+)\n    \}\n\}"
            matches = list(re.finditer(signature + body, src, re.M))
            if len(matches) != 1:
                raise ValueError(f"expected a total match in {file}/{name}")
            match = matches[0]
            arg, source, result, arms = match.groups()
            output = result.removeprefix("Option<").removesuffix(">")
            op = ops[f"seedbed_python.{file.replace('/', '.')}.{name}"]
            blocks.append("\n".join(proof(name, op, types, source, output, output != result, arms)))
            index = match.end(3)
            clause = f"\n    ensures {{ cases.Model-{name} {arg} result }}\n"
            src = src[:index] + clause + src[index + 1:]
            goal = f"{file.replace('/', '-')}-{name}-returns"
            text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
            text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = cases.link-{name} known.args.{arg} _ (grind default_tactic)
"""
        path.write_text(src)
    lib.write_text(text)
    (target / "specs/Cases.antt").write_text("\n".join(blocks))
