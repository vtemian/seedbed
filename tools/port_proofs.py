import argparse
import hashlib
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

import check_grammar
import link_rattle
import port_chunks
import port_examples
import port_grammar
import port_replay
import port_runtime
import port_specialize

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PREFIXES = ("Proofs", "Spec")
NATIVE = [
    "NativeAscii",
    "NativeLines",
    "NativeBlanks",
    "NativeUtf8",
    "NativeText",
    "NativeBlock",
    "NativeEntry",
]
LINKABLE = tuple(NATIVE[:end] for end in range(1, len(NATIVE) + 1))
ADAPTERS = LINKABLE + (["TextEq", "Transport"],)
REQUIRED_HELPERS = {
    "Proofs.Lexical.Lines": "tokenize_correct",
    "Spec": "grammar_fuel_stable grammar_fuel_enough parseRule_fuel_stable",
    "seedbed_python.lexer": "tokenize_well_formed tokenize_total tokenize_count",
    "seedbed_python.lexer.name": "constant_name_eq",
    "seedbed_python.parser": (
        "parse_factor_step parse_assignment_expression_step parse_total parse_file_total "
        "tokenize_then_parse parse_returns parse_sum_step parse_pass_stmt_rule_spec "
        "parse_file_correct parse_file_no_too_deep parse_rule_total tokenize_then_parse_correct "
        "parse_tstring_replacement_field_text"
    ),
    "seedbed_python.checkpass": (
        "meaning_const forward_const forward_alias forward_from meaning_module meaning_expr "
        "meaning_alias meaning_from forward_expr list_item_eq slice_some kind_at_eq mark_eq "
        "mark_list_eq step_all bad_iff is_imaginary_eq is_number_with_eq is_real_part_eq "
        "is_docstring_eq meaning_pos text_is_eq mapM_some_get check_alias_eq aliases_loop_eq "
        "check_complex_keys_loop_eq check_complex_value_eq visit_marked_eq grow_loop_eq "
        "check_complex_parts_correct check_conversions_correct escape_step_eq scan_escapes_eq "
        "string_escapes_eq escape_iff escape_token_eq check_escapes_correct future_import_step_eq "
        "scan_loop_eq check_future_imports_correct check_int_digits_correct check_mixed_bytes_correct "
        "field_step_eq check_fields_correct "
        "check_correct parse_checked_correct tokenize_then_parse_checked_correct"
    ),
}


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def result_hashes(work):
    for name in ("left-out.tsv", "out/fail.tsv"):
        if (work / name).stat().st_size:
            raise ValueError(f"incomplete proof check: {name}")
    files = [work / "manifest.json", work / "tree/antt-project.json"]
    for directory in ("out/draft", "tree/src", "statements"):
        paths = sorted(path for path in (work / directory).rglob("*") if path.is_file())
        if not paths:
            raise ValueError(f"missing proof artifacts in {directory}")
        files.extend(paths)
    return {path.relative_to(work).as_posix(): digest(path) for path in files}


def publish_result(work, reference):
    artifacts = result_hashes(work)
    if ("out/draft/Parity.jsonl" in artifacts) != (reference is not None):
        raise ValueError("unexpected proof comparison scope")
    record = dict(artifacts=artifacts, against=reference)
    pending = work / "complete.tmp"
    pending.write_text(json.dumps(record, sort_keys=True))
    pending.replace(work / "complete.json")


def checked_manifest(work):
    completion = work / "complete.json"
    if not completion.is_file():
        raise ValueError("missing completed proof check, rerun check")
    record = json.loads(completion.read_text())
    artifacts = result_hashes(work)
    if record["artifacts"] != artifacts:
        raise ValueError("proof artifacts changed since checking")
    if ("out/draft/Parity.jsonl" in artifacts) != (record["against"] is not None):
        raise ValueError("unexpected proof comparison scope")
    return json.loads((work / "manifest.json").read_text())


def reference_modules(folder):
    yield "Memo"
    prefixes = ("Spec.Lexical.start_", "Spec.Lexical.continue_")
    with (folder / "roots.txt").open() as roots:
        if any(s.startswith(prefixes) and s.rstrip().endswith("._proof_1_1") for s in roots):
            yield "Xid"


def overrides(folder):
    yield "overrides.dump"
    for module in reference_modules(folder):
        yield module.lower() + ".dump"


def hashes(folder):
    inputs = ("lean.dump", "roots.txt", *overrides(folder))
    return {name: digest(folder / name) for name in inputs}


def proof_sources(root):
    patterns = (
        "Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "crates/seedbed_python/Cargo.toml",
        "crates/seedbed_python/src/**/*.rs", "crates/seedbed_python/grammar/*",
        "lean/lean-toolchain", "lean/lakefile.lean", "lean/lake-manifest.json",
        "lean/SeedbedPython/*.lean",
        "rattle/python/reference/*.lean", "rattle/python/reference/*.lean.in", "rattle/python/reference/*.antt",
        "tools/port_*.py", "tools/compare_*.py", "tools/link_rattle.py", "tools/check_grammar.py",
        "tools/python_peg.py", "tools/aeneas.sha256",
    )
    sources = {
        path.relative_to(root).as_posix(): digest(path)
        for pattern in patterns for path in sorted(root.glob(pattern))
        if path.is_file()
    }
    for prefix in PREFIXES:
        for _, path in port_examples.python_modules(root / "lean", prefix):
            sources[path.relative_to(root).as_posix()] = digest(path)
    return sources


def check_sources(expected):
    if not expected:
        raise SystemExit("missing proof source inventory, rerun dump")
    current = proof_sources(ROOT)
    changed = sorted(k for k in current.keys() | expected.keys() if current.get(k) != expected.get(k))
    if changed:
        raise SystemExit("proof inputs changed, rerun dump: " + ", ".join(changed))


def modules():
    for prefix in PREFIXES:
        for module, _ in port_examples.python_modules(LEAN, prefix):
            yield module


def lexical_modules():
    lexer = (
        "Cursor Dispatch Encoding Indentation InterpolatedString Keywords LexerResult "
        "Name Number Operator Spec String TokenCapacity Tokenize"
    )
    direct = [f"Proofs.{name}" for name in lexer.split()]
    nested = [m for m in modules() if m.startswith(("Proofs.Lexical.", "Spec.Lexical."))]
    return sorted(direct + nested)


def selection(args):
    available = list(modules())
    if not available:
        raise SystemExit("no Seedbed Lean modules found")
    if args.module in ADAPTERS:
        return [s for module in args.module for s in ("-m", module, "-k", module)]
    if args.module:
        for name in args.module:
            if name not in available:
                raise SystemExit(f"unknown Seedbed module {name}")
        return [s for name in args.module for s in ("-m", name)]
    options = [s for name in available for s in ("-i", name)]
    if args.theorem:
        return options + [s for name in args.theorem for s in ("-r", name)]
    return options + [s for name in PREFIXES for s in ("-p", name)]


def lean_env(build):
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip()
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN, text=True)
    return dict(
        os.environ,
        LEAN_SYSROOT=prefix,
        LEAN_PATH=f"{build}:{paths.strip()}",
        LEAN_STACK_SIZE_KB="300000",
    )


def build_order(modules):
    order = TopologicalSorter()
    for name, text in modules.items():
        imports = re.findall(r"^[ \t]*(?:public[ \t]+)?import[ \t]+(.+)$", text, re.MULTILINE)
        local = []
        for dep in " ".join(imports).split():
            if dep in modules:
                local.append(dep)
            elif dep.split(".")[0] in PREFIXES:
                raise ValueError(f"{name} requires missing specialized module {dep}")
        order.add(name, *local)
    order.prepare()
    return order


def build_modules(modules, compile_one, jobs):
    order = build_order(modules)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        ready = deque()
        running = {}
        while order.is_active():
            ready.extend(order.get_ready())
            while ready and len(running) < jobs:
                name = ready.popleft()
                running[pool.submit(compile_one, name)] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                task.result()
                order.done(running.pop(task))


def compile_modules(modules, source, compiler, env):
    env["LEAN_PATH"] = f"{source}:{env['LEAN_PATH']}"

    def compile_one(module):
        file = Path(*module.split(".")).with_suffix(".lean")
        (source / file.parent).mkdir(parents=True, exist_ok=True)
        (source / file).write_text(modules[module])
        flags = ["-DmaxRecDepth=1024"] if module.startswith("Proofs.") else []
        subprocess.run(
            [*compiler, *flags, "-o", file.with_suffix(".olean"), file],
            cwd=source,
            env=env,
            check=True,
        )

    build_modules(modules, compile_one, int(os.environ.get("JOBS", "2")))


def all_sources(specialized):
    sources = {}
    for module in modules():
        text = specialized.get(module)
        if text is None:
            text = LEAN.joinpath(*module.split(".")).with_suffix(".lean").read_text()
        if module.startswith("Spec."):
            text, _ = port_examples.named(module, text)
        else:
            text = port_examples.separate(module, text)
        sources[module] = port_specialize.rewrite(module, text)
    return sources


def implementation_hashes(folder):
    source = folder / "implementation"
    port_runtime.check_inputs(source)
    files = ("seedbed_python.llbc", "SeedbedPython/Types.lean", "SeedbedPython/Funs.lean")
    return {
        "target": port_runtime.TARGET,
        "sources": json.loads((source / "sources.json").read_text()),
        "model": {name: digest(source / name) for name in files},
    }


def compile_implementation(folder, compiler, env):
    source = folder / "implementation"
    port_runtime.extract(source)
    paths = env["LEAN_PATH"].split(os.pathsep)
    libraries = [path for path in paths if not (Path(path) / "SeedbedPython").is_dir()]
    env["LEAN_PATH"] = os.pathsep.join([str(source), *libraries])
    for name in ("Types", "Funs"):
        file = Path("SeedbedPython") / f"{name}.lean"
        subprocess.run(
            [*compiler, "-M12000", "-DElab.async=false", "-o", file.with_suffix(".olean"), file],
            cwd=source, env=env, check=True,
        )


def compile_grammar(folder, lean, env, complete, implementation=False, examples_only=False):
    sources, iso = port_grammar.grammar(LEAN)
    if complete:
        sources = all_sources(sources)
        if examples_only:
            sources = {m: text for m, text in sources.items() if m.startswith("Spec.")}
    source = folder / "grammar"
    source.mkdir()
    (source / "Iso.lean").write_text(iso)
    compiler = [lean, "-j1", "-DwarningAsError=true"]
    subprocess.run([*compiler, "-DmaxRecDepth=1024", "Iso.lean"], cwd=source, env=env, check=True)
    if implementation:
        compile_implementation(folder, compiler, env)
        sources = port_replay.sources(sources)
    compile_modules(sources, source, compiler, env)


def export_terms(tools, folder, options, args):
    translator = tools / "translate"
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp)
        env = lean_env(build)
        lean = Path(env["LEAN_SYSROOT"]) / "bin/lean"
        source = translator / "lean"
        program = build / "dump"
        c = build / "Dump.c"
        subprocess.run([lean, "-c", c, "Dump.lean"], cwd=source, env=env, check=True)
        subprocess.run(
            [f"{lean}c", "-O2", "-o", program, c, "dump.c"], cwd=source, env=env, check=True
        )
        base = shutil.copytree(translator / "base", build / "base")
        subprocess.run(
            [lean, "-o", build / "TrOv.olean", "TrOv.lean"], cwd=base, env=env, check=True
        )
        subprocess.run([program, folder / "overrides.dump", "-a", "TrOv"], env=env, check=True)
        model = env.copy()
        reference = ROOT / "rattle/python/reference"
        if args.module in ADAPTERS:
            compiler = [lean, "-j1", "-DwarningAsError=true", "-DmaxRecDepth=1024"]
            for name in args.module:
                subprocess.run(
                    [*compiler, "-o", build / f"{name}.olean", f"{name}.lean"],
                    cwd=reference,
                    env=model,
                    check=True,
                )
        if args.grammar or args.specialize:
            compile_grammar(folder, lean, model, complete=args.specialize,
                            implementation=args.implementation, examples_only=args.examples)
        for prefix in PREFIXES:
            options.extend(["-k", prefix])
        subprocess.run(
            [program, folder / "lean.dump", *options, "-l", folder / "roots.txt"],
            cwd=LEAN,
            env=model,
            check=True,
        )
        helper_env = model if args.implementation else env
        for module in reference_modules(folder):
            name = module.lower() + ".dump"
            flags = ["-DmaxRecDepth=1024", "-DwarningAsError=true"] if module == "Xid" else []
            subprocess.run(
                [lean, *flags, "-o", build / f"{module}.olean", f"{module}.lean"],
                cwd=reference,
                env=helper_env,
                check=True,
            )
            subprocess.run([program, folder / name, "-a", module], env=helper_env, check=True)


def required_proofs():
    grammar = check_grammar.GRAMMAR
    rules = check_grammar.required(check_grammar.read_rules(grammar / "python.gram"))
    required = {f"seedbed_python.parser.parse_{rule.name}_spec" for rule in rules}
    required.update(
        f"{prefix}.{name}" for prefix, names in REQUIRED_HELPERS.items() for name in names.split()
    )
    listed = check_grammar.listed(grammar / "theorems.txt")
    expected = {name.rpartition(".")[2] for name in required}
    if sorted(listed) != sorted(expected - {"parse_pass_stmt_spec"}):
        raise SystemExit("theorems.txt disagrees with the required AnTT proof inventory")
    return required


def check_coverage(roots, required=None):
    missing = (required_proofs() if required is None else set(required)) - roots
    if missing:
        raise SystemExit("missing required proofs: " + ", ".join(sorted(missing)))


def check_examples(roots, modules):
    examples = port_examples.inventory(LEAN)
    required = {name for mod, names in examples.items() if not modules or mod in modules for name in names}
    check_coverage(roots, required)


def check_full_export(roots):
    check_coverage(roots)
    check_coverage(roots, {name for pair in port_examples.pairs() for name in pair})


def check_draft(draft, names, modules, specialized=False):
    if names:
        check_coverage(set(port_chunks.theorem_names(draft, None)), names)
    elif not modules or specialized:
        roots = set(port_chunks.theorem_names(draft))
        if not modules:
            check_full_export(roots)
        check_examples(roots, modules)
    elif modules == ["TextEq", "Transport"]:
        check_coverage(set(port_chunks.theorem_names(draft, modules)), {
            "seedbed_python.text_is_eq_same_text",
            "seedbed_python.text_is_loop_eq_same_text_loop",
            "seedbed_python.checkpass.same_text_eq",
        })


def export_proofs(args, tools, options):
    folder = args.folder.resolve()
    sources = proof_sources(ROOT)
    export_terms(tools, folder, options, args)
    check_sources(sources)
    if not (folder / "roots.txt").stat().st_size:
        raise SystemExit("no declarations from Proofs or Spec")
    if not args.theorem and args.specialize:
        roots = set((folder / "roots.txt").read_text().splitlines())
        if not args.module:
            check_full_export(roots)
        check_examples(roots, args.module)
    manifest = {
        "grammar": args.grammar or args.specialize,
        "modules": args.module,
        "theorems": args.theorem,
        "lean": (LEAN / "lean-toolchain").read_text().strip(),
        "sources": sources,
        "sha256": hashes(folder),
    }
    if args.implementation:
        manifest["implementation"] = implementation_hashes(folder)
    (folder / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")


def select_scope(args):
    if args.specialize and not (args.module or args.theorem):
        raise SystemExit("--specialize is for --module and --theorem selections")
    if args.native:
        args.module = NATIVE
    if args.grammar:
        args.module = port_grammar.MODULES
    if args.lexical:
        args.module = lexical_modules()
    if args.examples:
        args.module = list(port_examples.inventory(LEAN))
        args.specialize = True
    if not (args.module or args.theorem):
        args.specialize = True
    if args.specialize and args.module in ADAPTERS:
        raise SystemExit("the reference adapters use the original grammar")
    options = selection(args)
    if args.implementation:
        options.extend(["-r", "seedbed_python.parser.ParseBuffers"])
    return options


def dump(args, tools):
    options = select_scope(args)
    args.folder.mkdir(parents=True)
    subprocess.run(["make", "verify"], cwd=ROOT, check=True)
    export_proofs(args, tools, options)


def translator_for(tools, work):
    source = shutil.copytree(
        tools / "translate", work / "translate", ignore=shutil.ignore_patterns("target")
    )
    with (source / "base/REPAIR.txt").open("a") as repairs:
        name = "Aeneas.Std.IScalar.hBounds"
        print(f"\n{name}", file=repairs)
        for i in range(5, 9):
            print(f"_private.Aeneas.Std.Scalar.Core.0.{name}._proof_1_{i}", file=repairs)
    subprocess.run(
        ["cargo", "build", "--release", "--locked", "--offline", "--target-dir", work / "target"],
        cwd=source,
        check=True,
    )
    return work / "target/release/tr", source / "base"


def check(args, tools):
    folder = args.folder.resolve()
    manifest = json.loads((folder / "manifest.json").read_text())
    if manifest["sha256"] != hashes(folder):
        raise SystemExit("proof dump changed since extraction")
    if not (folder / "roots.txt").stat().st_size:
        raise SystemExit("no declarations from Proofs or Spec")
    names = manifest["theorems"]
    if args.against and "implementation" not in manifest:
        raise SystemExit("--against requires a Rattle implementation dump")
    if args.link and (names or manifest["modules"] not in LINKABLE or manifest["grammar"]):
        raise SystemExit("--link requires --native or a prefix of its modules in order")
    scope = names or manifest["modules"] or list(PREFIXES)
    model = "specialized grammar" if manifest.get("grammar") else "Rust reference"
    if "implementation" in manifest:
        if names or manifest["modules"] or not manifest["grammar"]:
            raise SystemExit("the Rattle implementation requires the full proof suite")
        if implementation_hashes(folder) != manifest["implementation"]:
            raise SystemExit("Rattle sources or generated model changed since extraction")
        model = "extracted Rattle library"
    check_sources(manifest.get("sources"))
    print(f"Checking the {model} in AnTT for", *scope, flush=True)
    work = args.output.resolve()
    work.mkdir(parents=True)
    antt = tools.parents[1]
    jobs = os.environ.get("JOBS", "4")
    env = dict(
        os.environ,
        PATH=f"{antt}/target/release:{os.environ['PATH']}",
        TR_THREADS=jobs,
        TR_OV=os.pathsep.join(str(folder / name) for name in overrides(folder)),
        JOBS=jobs,
    )
    env.pop("TR_SIGS", None)
    shutil.copyfile(folder / "manifest.json", work / "manifest.json")
    translator, base = translator_for(tools, work)
    shutil.copytree(base, work / "base")
    (work / "out").mkdir()
    subprocess.run(
        [translator, "run", folder / "lean.dump", work / "out", work / "base", *names],
        env=env,
        check=True,
    )
    failures = work / "out/fail.tsv"
    if not names and failures.stat().st_size:
        raise SystemExit(f"incomplete translation, see {failures}")
    draft = work / "out/draft"
    if manifest.get("grammar"):
        port_chunks.split(draft)
        env.setdefault("BATCH_MB", "24")
    check_draft(draft, names, manifest["modules"], manifest["grammar"])
    reference = None
    if args.against:
        import compare_witnesses

        compare_witnesses.attach(args.against, draft)
        reference = digest(args.against / "complete.json")
    subprocess.run(
        [sys.executable, tools / "check.py", work, antt, *(names or ["--all"])], env=env, check=True
    )
    if not names and (work / "left-out.tsv").stat().st_size:
        raise SystemExit("incomplete proof check")
    if args.link:
        link_rattle.verify(work, args.rattle.resolve(), jobs, manifest["modules"])
    if not names and not manifest["modules"] and manifest["grammar"]:
        publish_result(work, reference)


def main():
    parser = argparse.ArgumentParser(
        description="Translate Seedbed's Lean proofs for Rust and Rattle to AnTT."
    )
    parser.add_argument("--rattle", type=Path, default=ROOT / ".tools/rattle")
    commands = parser.add_subparsers(required=True)
    export = commands.add_parser("dump", help="verify Lean and export the selected proof terms")
    export.set_defaults(run=dump)
    export.add_argument("folder", type=Path)
    export.add_argument(
        "--specialize", action="store_true", help="use specialized types with --module or --theorem"
    )
    scope = export.add_mutually_exclusive_group()
    scope.add_argument(
        "--implementation", action="store_true", help="prove the full library extracted from rattle/python/src"
    )
    scope.add_argument(
        "--lexical", action="store_true", help="check the tokenizer and lexical rules"
    )
    scope.add_argument("--grammar", action="store_true", help="check the smaller grammar subset")
    scope.add_argument("--examples", action="store_true", help="export the specification examples")
    scope.add_argument("--native", action="store_true", help="export the models for --link")
    scope.add_argument("--module", action="append", default=[])
    scope.add_argument("--theorem", action="append", default=[])
    verify = commands.add_parser("check", help="translate the dump and check both AnTT kernels")
    verify.set_defaults(run=check)
    verify.add_argument("folder", type=Path)
    verify.add_argument("output", type=Path)
    verify.add_argument("--against", type=Path, help="check each proof against the Rust AnTT result")
    verify.add_argument("--link", action="store_true", help="prove Rattle's byte operations match Rust")
    args = parser.parse_args()
    if sys.platform == "linux":
        hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
        resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    try:
        args.run(args, args.rattle.resolve() / "antt/mathlib/tools")
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode) from error


if __name__ == "__main__":
    main()
