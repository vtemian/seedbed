import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path

import check_grammar
import compare_lean
import compare_proofs
import port_proofs
import port_runtime

STANDARD = "c55d3e2711b70cf04499215b8298cc98fb95eab6"


def git(root, *args, data=None, index=None):
    env = os.environ.copy()
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_PREFIX", "GIT_COMMON_DIR"):
        env.pop(key, None)
    if index is not None:
        env["GIT_INDEX_FILE"] = str(index)
    return subprocess.check_output(["git", *args], cwd=root, input=data, env=env)


def standard(path):
    if path.startswith("lean/Proofs/"):
        return check_grammar.python_module(Path(path).relative_to("lean/Proofs"))
    return path == "tools/port_grammar.py" or path.startswith(
        ("crates/seedbed_python/src/", "lean/SeedbedPython/")
    )


def indexed(root):
    inputs = ("crates/seedbed_python", "lean", "rattle/python", "tools")
    if git(root, "diff", "--name-only") or git(root, "ls-files", "--others", "--exclude-standard", "--", *inputs):
        raise ValueError(f"unindexed inputs in {root}")
    return git(root, "write-tree").decode().strip()


def project(root, pin, index):
    records = []
    for tree, pinned in ((indexed(root), False), (pin, True)):
        for entry in git(root, "ls-tree", "-rz", tree).split(b"\0"):
            if entry and standard(os.fsdecode(entry.split(b"\t", 1)[1])) == pinned:
                records.append(entry)
    git(root, "update-index", "-z", "--index-info", data=b"\0".join(records) + b"\0", index=index)
    return git(root, "write-tree", index=index).decode().strip()


def prepare(root, dest, pin):
    with tempfile.TemporaryDirectory() as work:
        index = Path(work) / "index"
        tree = project(root, pin, index)
        dest.mkdir()
        git(root, "checkout-index", "--all", f"--prefix={dest.resolve()}/", index=index)
        paths = git(root, "ls-files", "-z", index=index)
    git(dest, "init", "--quiet")
    git(dest, "update-index", "--add", "-z", "--stdin", data=paths)
    if indexed(dest) != tree:
        raise ValueError("the private reference differs from the projected tree")
    print(f"Standard Python model {pin} in indexed tree {tree}")


def validate(root, dest, pin):
    with tempfile.TemporaryDirectory() as work:
        if indexed(dest) != project(root, pin, Path(work) / "index"):
            raise ValueError("standard reference changed during verification")


def read(root, dump, result, intern, required):
    manifest = port_proofs.checked_manifest(result)
    if manifest != json.loads((dump / "manifest.json").read_text()):
        raise ValueError(f"wrong proof result for {dump}")
    if "implementation" in manifest or manifest["modules"] or manifest["theorems"] or not manifest["grammar"]:
        raise ValueError(f"expected a complete Rust proof check in {result}")
    if manifest["sources"] != port_proofs.proof_sources(root) or manifest["sha256"] != port_proofs.hashes(dump):
        raise ValueError(f"stale proof inputs for {dump}")
    expected = compare_proofs.inventory(root / "lean")
    lean = compare_lean.signatures((dump / "lean.dump").read_bytes(), expected, True, intern)
    antt = compare_proofs.statements(result / "out/draft", True, expected, required)
    return {name: (lean[name], antt[name]) for name in required} | {compare_lean.BOUND: lean[compare_lean.BOUND]}


def compare(root, folder):
    dest = folder / "standard"
    validate(root, dest, STANDARD)
    port_runtime.check_inputs(folder / "implementation/implementation")
    required = port_proofs.required_proofs()
    intern = {}
    left = read(root, folder / "packed", folder / "packed-result", intern, required)
    right = read(dest, folder / "reference", folder / "reference-result", intern, required)
    changed = sorted(str(name) for name in left if left[name] != right[name])
    if changed:
        raise ValueError("different required Rust statements: " + ", ".join(changed))
    print(f"Standard and packed Rust agree on {len(required)} required Lean and AnTT statements")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Replay Rattle proofs with the matching standard Rust model")
    parser.add_argument("command", choices=["prepare", "compare"])
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    if args.command == "prepare":
        prepare(port_proofs.ROOT, args.folder, STANDARD)
    else:
        compare(port_proofs.ROOT, args.folder)
