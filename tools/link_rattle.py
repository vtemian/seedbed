import filecmp
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

RATTLE = Path(__file__).resolve().parents[1] / "rattle/python"
AXIOMS = ["Prim.Axiom.ac", "Prim.Axiom.lem", "ml.Base.Choice.eps"]
ASCII = [
    ("byte_at", "ByteAt", "byte_model", "pos"),
    ("is_line_end", "LineEnd", "line_model", "byte"),
    ("is_digit", "Digit", "digit_model", "byte"),
    ("is_name_start", "NameStart", "start_model", "byte"),
    ("is_name_continue", "NameContinue", "continue_model", "byte"),
]
LINES = [
    ("is_blank", "IsBlank", "blank_model", "byte"),
    ("starts_gap", "StartsGap", "gap_model", "byte"),
    ("line_end_width", "LineEndWidth", "width_model", "pos"),
    ("scan_comment", "ScanComment", "comment_model", "start"),
]
BLANKS = [
    ("continuation_end", "ContinuationEnd", "joined_model", "backslash"),
    ("skip_blank", "SkipBlank", "skip_model", "pos"),
    ("scan_blanks", "ScanBlanks", "blanks_model", "start"),
]
UTF8 = [
    ("is_continuation", "Continuation", "continuation_model", "byte"),
    ("payload", "Payload", "payload_model", "byte"),
    ("second_in_range", "Second", "second_model", "first second"),
    ("decode_two", "DecodeTwo", "two_model", "source.now pos first"),
    ("decode_three", "DecodeThree", "three_model", "source.now pos first"),
    ("decode_four", "DecodeFour", "four_model", "source.now pos first"),
    ("decode", "Decode", "decode_model", "source.now pos"),
]
BOM = [
    ("has_byte_order_mark", "Bom", "bom_model", "source.now"),
]
EARLY_DECODER_RETURNS = {
    "decode_two": ["then-not-is_continuation"],
    "decode_three": ["then-not-second_in_range", "then-not-is_continuation"],
    "decode_four": ["then-not-second_in_range", "then-not-is_continuation", "then-not-is_continuation-2"],
}


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"expected exactly one occurrence of {old!r}")
    return text.replace(old, new)


def library(tree, target):
    lib = shutil.copytree(tree, target / "reference_model")
    project = lib / "antt-project.json"
    config = json.loads(project.read_text())
    if config["axioms"] != AXIOMS:
        raise SystemExit("unexpected axioms in the AnTT reference")
    config["mounts"] = {"std": "../../antt/lib", "native": "../../antt/lib/native"}
    project.write_text(json.dumps(config, indent=2) + "\n")
    (lib / "BUILD.bazel").write_text('''load("@rattle//bazel:antt.bzl", "antt_library")

antt_library(
    name = "ml",
    axioms = ["ml.Base.Choice.eps"],
    visibility = ["//visibility:public"],
)
''')


def build_file(target, *, large=False):
    source = (RATTLE / "BUILD.bazel").read_text()
    if large:
        crate = '    name = "seedbed_python",\n'
        source = replace_once(source, crate, crate + "    large = True,\n")
    logic = f'''load("@rattle//bazel:proofs.bzl", "rattle_logic")

MODEL_AXIOMS = {json.dumps(AXIOMS)}

rattle_logic(
    name = "logic",
    libraries = {{"//python/{target.name}/reference_model:ml": "ml"}},
    axioms = MODEL_AXIOMS,
)

'''
    source = re.sub(
        r"(rattle_(?:library|test|binary)\(\n)( +)name = ",
        r'\1\2logic = ":logic",\n\2axioms = MODEL_AXIOMS,\n\2name = ',
        source,
    )
    (target / "BUILD.bazel").write_text(logic + source)


def contract(source, function, model, argument, alias="reference"):
    header = (
        rf"(?m)^(#\[total\]\n[^\n]*\bfn {function}\([^\n]*\n(?:    requires [^\n]*\n)?)"
        r"    ensures (\{ [^\n]* \}|\{\n(?:        [^\n]*\n)+    \})$"
    )
    if argument in ("byte", "first second") or argument.startswith("source.now"):
        args = argument
    else:
        args = f"source.now {argument}"
    clause = rf"\1    ensures value \2\n    ensures model {{ {alias}.{model} {args} result }}"
    source, count = re.subn(header, clause, source)
    if count != 1:
        raise SystemExit(f"expected one total function with a result contract for {function}")
    return source


def goal(proofs, name, lemma, argument):
    if lemma in ("joined_model", "skip_model"):
        inputs = f"known.args.source.now known.args.{argument} _ (grind) (grind with_elements)"
    elif lemma == "blanks_model":
        if "-in_err-pos-" in name:
            result = "(Err known.in_err-pos.field-0) (grind default_tactic)"
        else:
            result = """_
    (elim known.not-then-pos-len.branch [
      | inl way ↦ blanks_stop _ _ _ known.loop-pos.invariant (grind with_elements)
      | inr way ↦ blanks_stop _ _ _ known.loop-pos.invariant (grind with_elements)
    ])"""
        inputs = f"known.args.source.now known.args.start {result}"
    elif argument == "first second":
        inputs = "known.args.first known.args.second _ (grind) (grind) (grind)"
    elif argument.startswith("source.now"):
        args = " ".join(f"known.args.{field}" for field in argument.split())
        if argument.endswith(" first"):
            width = {"two_model": 2, "three_model": 3, "four_model": 4}[lemma]
            result = "None" if "-returns-then-" in name else f"(Some (known.code.result, {width}))"
            inputs = f"{args} {result} known.requires (grind default_tactic)"
        else:
            inputs = f"{args} _ (grind default_tactic)"
    elif argument == "byte":
        inputs = "known.args.byte _ (grind) (grind)"
    else:
        inputs = f"known.args.source.now known.args.{argument} _ (grind with_elements)"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    proofs = replace_once(proofs, needs, needs + f"    {name}-goal,\n")
    return proofs + f"""
pub {name} {{𝓁}} : {name}-goal {{𝓁}}
{name} known = {lemma} {inputs}
"""


def attach(target, module, file, rows, alias):
    bridge = target / f"specs/{module}.antt"
    if not bridge.exists():
        shutil.copyfile(RATTLE / f"reference/{module}.antt", bridge)
        spec = target / "specs/Lib.antt"
        spec.write_text(f"pub mod {module}\n" + spec.read_text())
    src = target / f"src/lexer/{file}.rt"
    name = f"Rattle.seedbed_python.specs.{module}"
    source = src.read_text()
    start = source.index("ghost {")
    source = source[:start] + f"ghost {{ use {name} as {alias} }};\n" + source[start:]
    for function, model, _, argument in rows:
        source = contract(source, function, model, argument, alias)
    src.write_text(source)
    return name


def connect(target, module, file, rows, alias="reference"):
    name = attach(target, module, file, rows, alias)
    proof = target / "proofs/Lib.antt"
    imports = ", ".join(lemma for _, _, lemma, _ in rows)
    anchor = "from Rattle.core.specs.Lemmas.Auto use with_elements"
    proofs = replace_once(proof.read_text(), anchor, f"from {name} use {imports}\n{anchor}")
    for function, _, lemma, argument in rows:
        claim = f"lexer-{file}-{function}-returns-clause-model"
        proofs = goal(proofs, claim, lemma, argument)
        if function == "scan_blanks":
            proofs = replace_once(proofs, "Prelude use inl, inr", "Prelude use inl, inr, Err")
            error = f"lexer-{file}-{function}-returns-in_err-pos-clause-model"
            proofs = goal(proofs, error, lemma, argument)
        cases = EARLY_DECODER_RETURNS.get(function, ())
        if function == "line_end_width":
            cases = ("then-byte_at-eq10", "then-is_line_end")
        for case in cases:
            branch = f"lexer-{file}-{function}-returns-{case}-clause-model"
            proofs = goal(proofs, branch, lemma, argument)
    proof.write_text(proofs)


def connect_text(target):
    rows = [("check_text", "CheckText", "success_model", "source.now")]
    module = attach(target, "NativeText", "encoding", rows, "textRef")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    goal = "lexer-encoding-check_text-returns"
    proofs = replace_once(
        lib.read_text(),
        needs,
        f"from {module} use success_model, error_model\n{needs}"
        f"    {goal}-clause-model-goal, {goal}-in_err-pos-clause-model-goal,\n",
    )
    lib.write_text(proofs + f"""
pub {goal}-clause-model {{𝓁}} : {goal}-clause-model-goal {{𝓁}}
{goal}-clause-model known = success_model known.args.source.now (grind with_elements)

pub {goal}-in_err-pos-clause-model {{𝓁}} : {goal}-in_err-pos-clause-model-goal {{𝓁}}
{goal}-in_err-pos-clause-model known =
    error_model known.args.source.now known.in_err-pos.field-0
      (earlier known.args.source.now 0 known.loop-pos.pos known.in_err-pos.field-0
        known.loop-pos.invariant (grind only (known.check_window-pos.ensures.value, known.in_err-pos.is)))
""")


def connect_block(target):
    rows = [("ascii_block", "AsciiBlock", "block_model", "pos")]
    module = attach(target, "NativeBlock", "ascii", rows, "blockRef")
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    proofs = replace_once(
        lib.read_text(),
        needs,
        f"from {module} use block_model\nfrom Rattle.seedbed_python.specs use ascii_block_iff\n{needs}",
    )
    for case in ("", "-then-len-lt32"):
        goal = f"lexer-ascii-ascii_block-returns{case}-clause-model"
        proofs = replace_once(proofs, needs, needs + f"    {goal}-goal,\n")
        evidence = "(grind default_tactic)"
        if not case:
            evidence = "(block_done known.args.source.now known.args.pos _ _ known.loop-index.invariant (grind))"
        proofs += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known =
    block_model known.args.source.now known.args.pos _
      (ascii_block_iff _ _) {evidence}
"""
    lib.write_text(proofs)


def connect_entry(target):
    ascii_spec = target / "specs/NativeAscii.antt"
    ascii_spec.write_text(replace_once(
        ascii_spec.read_text(), "use is_digit, is_line_end,", "use is_digit, is_line-end as is_line_end,"
    ))
    shutil.copyfile(RATTLE / "reference/NativeEntry.antt", target / "specs/NativeEntry.antt")
    spec = target / "specs/Lib.antt"
    spec.write_text("pub mod NativeEntry\n" + spec.read_text())
    lexer = target / "src/lexer.rt"
    module = "Rattle.seedbed_python.specs.NativeEntry"
    text_import = "ghost { use Rattle.seedbed_python.specs.SourceText as source_text };"
    source = replace_once(lexer.read_text(), text_import, f"ghost {{ use {module} as entryRef }};\n{text_import}")
    anchor = "\n{\n    check_text(source)?;"
    clause = """
    ensures model {
        elim result [
          | Ok _ ↦ source_text.Valid source.now 0 (length source.now)
          | Err e ↦ ¬ (source_text.Valid source.now 0 (length source.now)) →
              entryRef.Rejects source.now e
        ]
    }"""
    lexer.write_text(replace_once(source, anchor, clause + anchor))
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    goal = "lexer-tokenize-returns-in_err-check_text-clause-model"
    proofs = replace_once(
        lib.read_text(), needs, f"from {module} use reject_model\n{needs}    {goal}-goal,\n"
    )
    lib.write_text(proofs + f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = λ _.
    reject_model known.args.source.now known.in_err-check_text.field-0
      (grind only (known.check_text.ensures.value, known.in_err-check_text.is))
""")


def prepare(tree, target, modules):
    for directory in ("src", "tests", "examples", "specs", "proofs"):
        shutil.copytree(RATTLE / directory, target / directory)
    library(tree, target)
    build_file(target)
    connect(target, "NativeAscii", "ascii", ASCII)
    if "NativeLines" in modules:
        connect(target, "NativeLines", "cursor", LINES)
    if "NativeBlanks" in modules:
        connect(target, "NativeBlanks", "cursor", BLANKS, alias="blankRef")
        ascii_spec = target / "specs/NativeAscii.antt"
        ascii_spec.write_text(replace_once(
            ascii_spec.read_text(),
            "from ml.Aeneas.Std.Primitives use Result",
            "from ml.Aeneas.Std.Primitives use Aeneas-Std-Result as Result",
        ))
    if "NativeUtf8" in modules:
        proof = target / "proofs/Lib.antt"
        proof.write_text(replace_once(
            proof.read_text(), "Prelude use inl, inr, Err", "Prelude use inl, inr, Err, Some, None"
        ))
        connect(target, "NativeUtf8", "name", UTF8)
        connect(target, "NativeUtf8", "encoding", BOM)
    if "NativeText" in modules:
        connect_text(target)
    if "NativeBlock" in modules:
        connect_block(target)
    if "NativeEntry" in modules:
        connect_entry(target)


def verify(work, rattle, jobs, modules):
    with tempfile.TemporaryDirectory(prefix="linked_", dir=RATTLE) as tmp:
        target = Path(tmp)
        prepare(work / "tree", target, modules)
        subprocess.run(
            [
                "bazel", "build", f"--override_module=rattle={rattle}/rattle", f"--jobs={jobs}",
                ":bench", f"//python/{target.name}:bench",
            ],
            cwd=RATTLE,
            check=True,
        )
        binaries = RATTLE.parent / "bazel-bin/python"
        linked = binaries / target.name
        verdict = linked / "bench.verdict.axioms"
        if re.findall(r"^axiom (\S+),", verdict.read_text(), re.M) != AXIOMS:
            raise SystemExit("unexpected axioms in the linked verdict")
        if not filecmp.cmp(binaries / "bench", linked / "bench", shallow=False):
            raise SystemExit("the linked benchmark differs from the ordinary O3 build")
        shutil.copyfile(verdict, work / verdict.name)
        print("Linked Rattle proof passed. Both O3 benchmark binaries are identical.")
