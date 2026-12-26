import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from itertools import islice
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "rattle/python/src"
TOOLS = ROOT / ".tools/aeneas"
TARGET = "x86_64-unknown-linux-gnu"
DIRECTIVES = {
    "lib": '#![targets("x86_64-linux")]',
    "lexer/ascii": "#![dialect(Rattle)]",
    **dict.fromkeys(("check", "lexer", "parser", "token", "tree"), "#![dialect(Rust)]"),
}
ATTRIBUTES = {
    "#[derive(Clone, Copy)]", "#[derive(Clone)]", "#[derive(Clone, Copy, PartialEq, Eq)]",
    "#[inline]", "#[inline(always)]", "#[must_use]",
}
TESTS = "#[cfg(test)]\nmod tests {"
TOKEN = re.compile(
    r'''[ \t\n]+|b?"(?:[^"\\]|\\[^\n])*"|b?'(?:[^'\\\n]|\\(?:x[0-9a-fA-F]{2}|u\{[\w]+\}|.))'|'''
    r"'[a-zA-Z_]\w*|[A-Za-z_0-9]+|//|/\*|::|->|=>|\.\.=|\.\.|\S"
)
CLOSER = {"(": ")", "[": "]", "{": "}"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def tokens(source):
    end = 0
    for token in TOKEN.finditer(source):
        text = token.group()
        require(token.start() == end and text not in ('"', "'", "//", "/*", "\\"),
                f"unsupported token near {source[end:end+40]!r}")
        end = token.end()
        if not text.isspace():
            yield text, token.start(), end
    require(end == len(source), "unrecognized suffix")


def after_brace(stream):
    depth = 1
    for word, _, end in stream:
        depth += (word == "{") - (word == "}")
        if depth == 0:
            return end
    raise ValueError("unclosed brace")


def erase(name, text):
    source, marker, tests = text.partition(TESTS)
    if marker:
        require(not tests[after_brace(tokens(tests)):].strip(), "unexpected item after tests")
    if name in DIRECTIVES:
        header = DIRECTIVES[name]
        require(source.startswith(header + "\n"), f"unexpected target or dialect in {name}")
        source = source[len(header):]
    stream = list(tokens(source))
    stream.append(("", len(source), len(source) + 1))
    clauses = ("requires", "ensures", "total_if", "panics_only_if")
    out, stack = [], []
    start = i = 0
    signature = False
    while i < len(stream) - 1:
        word, pos, end = stream[i]
        if word == "fn":
            require(len(stack) <= 1 and not signature, "nested function")
            signature = True
        if word == "{":
            signature = False
        if word in CLOSER:
            stack.append(CLOSER[word])
        elif word in CLOSER.values():
            require(stack and stack.pop() == word, "unbalanced delimiter")
        if word == "#":
            end = source.index("\n", pos)
            attr = source[pos:end]
            if attr in ATTRIBUTES:
                i += 1
                continue
            require(attr == "#[total]" and not signature, f"unexpected attribute {attr}")
            i += 4
            require(stream[i][0] in ("pub", "fn"), "total without function")
        elif word == "ghost" or word in clauses:
            ghost = word == "ghost"
            require((not stack and not signature) if ghost else signature, f"misplaced {word}")
            i += 1
            if word == "ensures" and re.fullmatch("[a-z_]+", stream[i][0]):
                i += 1
            require(stream[i][0] == "{", f"missing brace after {word}")
            i += 1
            end = after_brace(islice(stream, i, None))
            while stream[i][2] <= end:
                i += 1
            if ghost:
                require(re.fullmatch(r"ghost \{ (?:from [\w.]+ )?use [\w.?, ]+ \}", source[pos:end]),
                        "expected ghost import")
                require(stream[i][0] == ";", "expected end of ghost import")
                end = stream[i][2]
                i += 1
            else:
                require(stream[i][0] in (*clauses, "{"), "expected function body")
        else:
            i += 1
            continue
        line = source.rfind("\n", 0, pos) + 1
        require(not source[line:pos].strip() and source[end:end+1] == "\n", "partial line")
        out.append(source[start:line])
        if word == "#" and not source[:line].endswith("\n\n"):
            out.append("\n")
        start = end + 1
    require(not stack and not signature, f"unfinished item in {name}")
    return "".join(out) + source[start:] + marker + tests


def sources():
    require((SOURCE / "lib.rt").is_file(), "missing library")
    require(not any(SOURCE.rglob("*.rs")), "mixed source extensions")
    for path in sorted(SOURCE.rglob("*.rt")):
        rel = path.relative_to(SOURCE)
        name = rel.with_suffix("").as_posix()
        text = path.read_bytes().decode()
        yield rel.with_suffix(".rs"), erase(name, text), hashlib.sha256(text.encode()).hexdigest()


def project(folder):
    folder.mkdir(parents=True)
    (folder / "Cargo.toml").write_text(
        '[package]\nname="seedbed_python"\nversion="0.0.0"\nedition="2024"\n\n[workspace]\n'
    )
    hashes = {}
    for path, body, digest in sources():
        target = folder / "src" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(body)
        hashes[str(path.with_suffix(".rt"))] = digest
    (folder / "sources.json").write_text(json.dumps(hashes, indent=2) + "\n")


def check_inputs(folder):
    model = json.loads((folder / "seedbed_python.llbc").read_bytes())["translated"]
    require(model["crate_name"] == "seedbed_python" and model["preset"] == "Aeneas", "wrong crate")
    targets = model["target_information"]
    require([t["key"] for t in targets] == [TARGET], "wrong target")
    files = {}
    for file in model["files"]:
        if file and file.get("crate_name") == "seedbed_python":
            name = file["name"]["Local"]
            require(name not in files, f"duplicate input file: {name}")
            files[name] = file["contents"]
    inputs = {}
    hashes = json.loads((folder / "sources.json").read_text())
    for path, body, digest in sources():
        name = str(Path("src") / path)
        require(hashes.pop(str(path.with_suffix(".rt")), None) == digest, f"changed source: {name}")
        inputs[path] = (folder / name).read_bytes()
        require(files.pop(name, None) == body == inputs[path].decode(),
                f"source disagrees with Charon: {name}")
    require(not files and not hashes, "unexpected input files")
    return inputs


def erased_package(inputs, package):
    rattle = SOURCE.parent
    shutil.copyfile(rattle / "BUILD.bazel", package / "BUILD.bazel")
    for directory in ("examples", "tests"):
        shutil.copytree(rattle / directory, package / directory)
    for path, body in inputs.items():
        name = path.with_suffix("").as_posix()
        source = DIRECTIVES.get(name, "").encode() + body
        require(erase(name, source.decode()).encode() == body, f"round trip failed: {path}")
        target = package / "src" / path.with_suffix(".rt")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source)
    proofs = package / "proofs"
    proofs.mkdir()
    (proofs / "Lib.antt").write_text("""from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where

pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic
""")
    (proofs / "Invariants.antt").write_text("""from RattleGenerated.Prelude use ThisTarget
mod invariants ⦃this_target : ThisTarget⦄ where

from Prim.Native.Nat use ◌+◌, ◌≤◌
from Rattle.seedbed_python.crate.given use lexer-ascii-ascii_block-given
from native.List use length

abbrev pub lexer-ascii-ascii_block {𝓁} : lexer-ascii-ascii_block-given {𝓁, _}
lexer-ascii-ascii_block = record {
  loop-index = λ now. now.index ≤ 32 × now.args.pos + 32 ≤ length now.source.now;
}
""")


PROGRAMS = ("bench", "tokens", "tree")


def checked_outputs(folder):
    outputs = {}
    for program in PROGRAMS:
        require(not (folder / f"{program}.verdict.axioms").exists(),
                f"conditional verdict in {folder}: {program}")
        data = (folder / program).read_bytes()
        require(data and (folder / f"{program}.verdict").read_bytes() == data,
                f"verdict differs in {folder}: {program}")
        cache = folder / f"{program}.verdict.cache"
        quoted = {p.name: p.read_bytes() for p in cache.glob("Quoted*.oantt")}
        require(quoted.get("Quoted-seedbed_python.oantt") and all(quoted.values()),
                f"missing quoted Seedbed MIR in {folder}: {program}")
        outputs[program] = data, quoted
    return outputs


def compare_outputs(original, erased):
    for name in PROGRAMS:
        left, quoted = original[name]
        right, other = erased[name]
        require(quoted == other, f"erasure changed quoted MIR for {name}")
        require(left == right, f"erasure changed {name}")
        print(f"{name}: {len(quoted)} identical MIR files, O3 SHA-256 {hashlib.sha256(left).hexdigest()}")


def ordinary_library(build):
    before, marker, drivers = build.partition("    rattle_binary(")
    require(drivers.count('":seedbed_python"') == 1, "unexpected example dependencies")
    return before + marker + drivers.replace('":seedbed_python"', '"//python:seedbed_python"')


def compare(folder, rattle, jobs):
    inputs = check_inputs(folder)
    workspace = SOURCE.parent
    with tempfile.TemporaryDirectory(prefix="erased_", dir=workspace) as work:
        package = Path(work)
        erased_package(inputs, package)
        build = package / "BUILD.bazel"
        peer = build.read_text()
        targets = [f"//python/{package.name}:{name}" for name in PROGRAMS]

        def run(config):
            build.write_text(config)
            subprocess.run(
                ["bazel", "build", f"--override_module=rattle={rattle}/rattle", f"--jobs={jobs}", *targets],
                cwd=workspace, check=True,
            )
            return checked_outputs(workspace.parent / "bazel-bin/python" / package.name)

        original = run(ordinary_library(peer))
        erased = run(peer)
        compare_outputs(original, erased)


def extract(folder):
    project(folder)
    llbc = "seedbed_python.llbc"
    subprocess.run(
        [TOOLS / "charon", "cargo", "--preset=aeneas", "--dest-file", llbc, "--", "--target", TARGET],
        cwd=folder, check=True,
    )
    check_inputs(folder)
    dest = folder / "SeedbedPython"
    dest.mkdir()
    subprocess.run(
        [TOOLS / "aeneas", "-backend", "lean", llbc, "-dest", dest.resolve(), "-split-files",
         "-loops-to-rec", "-max-heartbeats", "3000000"],
        cwd=folder, check=True,
    )
    require({p.name for p in dest.glob("*.lean")} == {"Funs.lean", "Types.lean"},
            "unexpected external definitions")
    for path in dest.glob("*.lean"):
        require(not re.search(r"\b(sorry|axiom|admit|native_decide)\b", path.read_text()),
                f"incomplete extraction in {path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Extract the executable subset of the Rattle library")
    parser.add_argument("folder", type=Path)
    parser.add_argument("--compare", action="store_true", help="compare O3 builds from an existing extraction")
    parser.add_argument("--rattle", type=Path, default=ROOT / ".tools/rattle")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.compare:
        compare(args.folder, args.rattle.resolve(), args.jobs)
    else:
        extract(args.folder)
