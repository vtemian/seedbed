import argparse
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from rattle import ROOT, check_training

LIBRARY = {
    "core": (),
    "os": ("core",),
    "access": ("core", "os"),
    "global": ("core",),
    "alloc": ("core", "global"),
    "heap": ("core", "access", "os"),
    "std": ("core", "access", "alloc", "global", "heap", "os"),
}
CRATES = {
    **LIBRARY,
    "seedbed_python": ("core", "std"),
    "base": ("core", "std"),
    "bench": ("core", "std", "seedbed_python", "base"),
}
REPORT = """
    let counts = base::counts::with_earlier("no_previous_counts", true);
    for (_, line) in base::counts::functions(&counts) {
        println!("{line}");
    }
}
"""


def instrument(source):
    if source.count("fn main() {") != 1 or not source.endswith("\n}\n"):
        raise ValueError("unexpected benchmark driver")
    return source[:-2] + REPORT


def checked_profile(calls, paths, lines, repetitions=0):
    if not calls or not calls.endswith("\n") or any(
        not re.fullmatch(r"c [a-f0-9]{16} [a-f0-9]{16}", line) for line in calls.splitlines()
    ):
        raise ValueError("expected an inlining profile")
    n = len(paths) + 3 + repetitions
    check_training(paths, lines[:n], repetitions)
    functions = lines[n:]
    found = False
    for line in functions:
        match = re.fullmatch(r"f [a-f0-9]{16} [a-f0-9]{8} ([1-9a-z][0-9a-z]*)(?: (\S+) ([a-z0-9]+))?", line)
        if not match or (match[3] and len(match[3]) != 2 * len(match[1])):
            raise ValueError("invalid block profile")
        if match[2] and match[2].startswith("seedbed_python::"):
            found = True
    if not found:
        raise ValueError("no named Seedbed functions in the profile")
    return calls + "\n".join(functions) + "\n"


def measure(work, tree, compiler, profile, paths, repetitions=0):
    def step(crate, action, *args):
        subprocess.run(
            [compiler, action, "--library-crates", ",".join(LIBRARY), "--crate-name", crate,
             "--output", f"{crate}.{action}", *args],
            cwd=work, check=True,
        )

    driver = ROOT / "rattle/python/examples/bench/main.rt"
    (work / "main.rt").write_text(instrument(driver.read_text()))
    (work / "lib.rt").write_text('#![dialect(Rust)]\npub mod counts;\n')
    shutil.copyfile(tree / "compiler/base/src/counts.rt", work / "counts.rt")
    roots = {name: tree / "library" / name / "src/lib.rt" for name in LIBRARY}
    roots.update(seedbed_python=ROOT / "rattle/python/src/lib.rt", base=work / "lib.rt", bench=work / "main.rt")
    for name, deps in CRATES.items():
        flags = []
        for dep in deps:
            flags += ["--interface", f"{dep}.interface", "--codegen-interface", f"{dep}.codegen-interface"]
        if name != "bench":
            step(name, "interface", *flags, roots[name])
            step(name, "codegen-interface", *flags, roots[name])
        step(name, "bodies", *flags, roots[name])

    step("bench", "object", "-O3", "--whole-program", "--profile", profile, "bench.bodies",
         *(f"{name}.bodies" for name in CRATES if name != "bench"))
    step("bench", "link", "--unproved", "bench.object")
    binary = work / "bench.link"
    binary.chmod(0o700)
    run = subprocess.run([binary, str(repetitions)], cwd=work, input="\n".join(map(str, paths)),
                         stdout=subprocess.PIPE, text=True, check=True)
    return run.stdout.splitlines()


def train(profile, tree, compiler, repetitions=0):
    paths = sorted((ROOT / "tools").glob("*.py"))
    if not paths:
        raise ValueError("empty training corpus")
    calls = profile.read_text()
    with tempfile.TemporaryDirectory() as folder:
        lines = measure(Path(folder), tree, compiler, profile, paths, repetitions)
    output = checked_profile(calls, paths, lines, repetitions)
    profile.write_text(output)
    print(f"Added {len(output.splitlines()) - len(calls.splitlines())} function profiles on {len(paths)} files")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Measure Rattle block counts after inlining")
    parser.add_argument("profile", type=Path)
    parser.add_argument("tree", type=Path)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--repetitions", type=int, choices=(0, 1), default=0,
                        help="include one run of all benchmark stages after input selection")
    args = parser.parse_args()
    train(args.profile.resolve(), args.tree.resolve(), args.compiler.resolve(), args.repetitions)
