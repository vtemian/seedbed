import argparse
import filecmp
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

import link_rattle as link
import native_types
import port_chunks
import port_proofs

LIBRARIES = ("Base", "Aeneas", "AeneasMeta", "Batteries", "Init", "Mathlib", "SeedbedPython", "Std")
PARTS = ("Types", "FunsPart001")


def validate(folder, result):
    manifest = json.loads((result / "manifest.json").read_text())
    if manifest != json.loads((folder / "manifest.json").read_text()):
        raise ValueError("the implementation and its proof result differ")
    if "implementation" not in manifest or manifest["modules"] or manifest["theorems"] or not manifest["grammar"]:
        raise ValueError("expected a full implementation export")
    if manifest["implementation"] != port_proofs.implementation_hashes(folder):
        raise ValueError("changed Rattle implementation")
    port_proofs.check_sources(manifest["sources"])
    if manifest["sha256"] != port_proofs.hashes(folder):
        raise ValueError("proof dump changed since extraction")
    if (result / "left-out.tsv").stat().st_size or (result / "out/fail.tsv").stat().st_size:
        raise ValueError("incomplete proof check")


def library(tree, target):
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        src = base / "src"
        src.mkdir()
        shutil.copyfile(tree / "antt-project.json", base / "antt-project.json")
        for name in LIBRARIES:
            if name == "SeedbedPython":
                (src / name).mkdir()
                (src / "SeedbedPython.antt").write_text("".join(f"pub mod {part}\n" for part in PARTS))
                for part in PARTS:
                    file = f"{part}.antt"
                    shutil.copyfile(tree / "src" / name / file, src / name / file)
            else:
                if (tree / "src" / name).is_dir():
                    shutil.copytree(tree / "src" / name, src / name)
                file = f"{name}.antt"
                shutil.copyfile(tree / "src" / file, src / file)
        (src / "Lib.antt").write_text("".join(f"pub mod {name}\n" for name in LIBRARIES))
        link.library(base, target)


def contract(target, file, function, arg, clause, model, proof):
    module = "Rattle.seedbed_python.specs.Results"
    source = target / f"src/{file}.rt"
    signature = rf"(?m)^(#\[total\]\n[^\n]*\bfn {function}\([^\n]*\n)"
    original = re.escape(f"    ensures {{ {clause} }}\n{{")
    clauses = rf"\1    ensures value {{ {clause} }}\n    ensures model {{ direct.{model} {arg} result }}\n{{"
    text, count = re.subn(signature + original, clauses, source.read_text())
    if count != 1:
        raise ValueError(f"expected a total definition of {function} with its original contract")
    anchor = text.index("ghost {")
    source.write_text(text[:anchor] + f"ghost {{ use {module} as direct }};\n" + text[anchor:])
    lib = target / "proofs/Lib.antt"
    goal = f"{file.replace('/', '-')}-{function}-returns-clause-model"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    text = link.replace_once(lib.read_text(), needs, f"from {module} use {proof}\n{needs}    {goal}-goal,\n")
    lib.write_text(text + f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof} known.args.{arg} _ (grind default_tactic)
""")


def prepare(folder, result, target):
    validate(folder, result)
    for name in ("src", "tests", "examples", "specs", "proofs"):
        shutil.copytree(link.RATTLE / name, target / name)
    library(result / "tree", target)
    link.build_file(target)
    types = folder / "implementation/SeedbedPython/Types.lean"
    rows = port_chunks.rows(result / "out/draft/SeedbedPython.Types.jsonl")
    specs = target / "specs"
    (specs / "Projection.antt").write_text(native_types.projections(types.read_text(), rows))
    shutil.copyfile(link.RATTLE / "linked/Results.antt", specs / "Results.antt")
    root = specs / "Lib.antt"
    root.write_text("pub mod Projection\npub mod Results\n" + root.read_text())
    contract(target, "parser/action", "widen", "value", "result ≡ value", "Widen", "widen")
    contract(target, "parser", "memo_found", "entry", "result ≡ Ok (memo.found entry)", "MemoFound", "memo_found")


def verify(folder, result, rattle, jobs):
    with tempfile.TemporaryDirectory(prefix="model_", dir=link.RATTLE) as tmp:
        target = Path(tmp)
        prepare(folder, result, target)
        subprocess.run(
            ["bazel", "build", f"--override_module=rattle={rattle}/rattle", f"--jobs={jobs}",
             ":bench", f"//{target.name}:bench"],
            cwd=link.RATTLE,
            check=True,
        )
        builds = link.RATTLE / "bazel-bin"
        peer = builds / target.name
        verdict = peer / "bench.verdict.axioms"
        if re.findall(r"^axiom (\S+),", verdict.read_text(), re.M) != link.AXIOMS:
            raise SystemExit("unexpected axioms in the implementation link")
        if not filecmp.cmp(builds / "bench", peer / "bench", shallow=False):
            raise SystemExit("the implementation link changed the benchmark")
        shutil.copyfile(verdict, result / "implementation.verdict.axioms")
        print("Native implementation contracts checked with identical O3 output")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Link native contracts to the extracted Rattle functions")
    parser.add_argument("folder", type=Path)
    parser.add_argument("result", type=Path)
    parser.add_argument("--rattle", type=Path, default=link.RATTLE.parent / ".tools/rattle")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    verify(args.folder.resolve(), args.result.resolve(), args.rattle.resolve(), args.jobs)
