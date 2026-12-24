from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from . import choices, plans


SPEC = Path("lean/Spec/TypeScript/Full")
PROOF = Path("lean/Proofs/TypeScript/Check")
RUST = Path("crates/seedbed_typescript/src/check")
PATTERNS = [
    SPEC / "CheckChoice*.lean",
    PROOF / "FullChoice*.lean",
    RUST / "*/marks.rs",
    RUST / "*/plan.rs",
]


def owns(path):
    if path.parent == SPEC:
        return path.name not in {"CheckChoice.lean", "CheckChoiceFields.lean"}
    if path.parent == PROOF:
        return not path.name.endswith("Body.lean")
    return path.parent.parent == RUST


def paths(root):
    return {p.relative_to(root) for pat in PATTERNS for p in root.glob(str(pat))
            if owns(p.relative_to(root))}


def index_paths(root, *args):
    data = subprocess.check_output(["git", *args, "-z", "--", *PATTERNS], cwd=root)
    files = (Path(os.fsdecode(path)) for path in data.split(b"\0") if path)
    return {p for p in files if owns(p)}


def fail(message, files):
    if files:
        raise ValueError(message + "\n" + "\n".join(f"  {p}" for p in sorted(files)))


def tracked(root, present, compare):
    index = index_paths(root, "ls-files", "--cached")
    fail("Missing choice outputs in the working tree", index - present)
    fail("Untracked choice outputs", present - index)
    if compare:
        fail("Choice outputs differ from the index",
             index_paths(root, "diff", "--no-ext-diff", "--no-renames", "--name-only"))


def catalogue(root):
    env = os.environ.copy()
    for key in ("GIT_DIR", "GIT_INDEX_FILE", "GIT_WORK_TREE"):
        env.pop(key, None)
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "../tools/typescript/check_choices/ChoiceCatalogue.lean"],
        cwd=root / "lean", env=env, stdout=subprocess.PIPE, check=False)
    if result.returncode:
        sys.stderr.buffer.write(result.stdout)
        result.check_returncode()
    return json.loads(result.stdout)


def sources(model):
    families, code = choices.load(model)
    outputs = {}
    for rule, group in families.items():
        spec = SPEC / ("Check" + group.scope)
        proof = PROOF / ("Full" + group.scope)
        outputs[spec.with_suffix(".lean")] = choices.ranked(group)
        if rule in code:
            outputs[RUST / rule / "plan.rs"] = plans.lower(group, code[rule])
            outputs[proof.with_suffix(".lean")] = plans.bridge(group, code[rule])
        else:
            outputs[RUST / rule / "marks.rs"] = choices.mark_rust(group)
            outputs[PROOF / (proof.name + "Marks.lean")] = choices.mark_proof(group)
            outputs[proof.with_suffix(".lean")] = plans.context_bridge(group)
    return outputs


def render(root, outputs):
    results = {}
    for path, text in outputs.items():
        data = text.encode("utf-8")
        if path.suffix == ".rs":
            data = subprocess.check_output(
                ["rustfmt", "--edition", "2024", "--config-path", "rustfmt.toml", "--emit", "stdout"],
                input=data, cwd=root)
        choices.require(data.endswith(b"\n") and b"\r" not in data, f"Bad line endings for {path}")
        results[path] = data
    return results


def sync(root, expected, write):
    present = paths(root)
    wanted = set(expected)
    choices.require(wanted, "No choice groups")
    fail("Unexpected choice destinations",
         {p for p in wanted if not owns(p) or not any(p.match(pat) for pat in PATTERNS)})
    fail("Obsolete choice outputs. Review and remove them before regenerating.", present - wanted)
    fail("Expected ordinary files at the choice paths",
         {p for p in wanted if (root / p).resolve() != root / p
          or ((root / p).exists() and not (root / p).is_file())})
    changed = sorted(p for p, data in expected.items()
                     if p not in present or (root / p).read_bytes() != data)
    if not write:
        fail("Stale choice outputs. Run make ts-generate.", changed)
        tracked(root, present, False)
        return
    for p in changed:
        dest = root / p
        dest.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=dest.parent) as temp:
            fresh = Path(temp) / p.name
            fresh.write_bytes(expected[p])
            fresh.replace(dest)


def main():
    parser = argparse.ArgumentParser(description="Lower Lean syntax classifiers and exact witnesses")
    select = parser.add_mutually_exclusive_group(required=True)
    for option in ("write", "check", "index"):
        select.add_argument("--" + option, action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    if args.index:
        present = paths(root)
        choices.require(present, "No installed choice outputs")
        tracked(root, present, True)
    else:
        sync(root, render(root, sources(catalogue(root))), args.write)


if __name__ == "__main__":
    main()
