from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


PARSER = Path("crates/seedbed_typescript/src/parser")
PROOFS = Path("lean/Proofs/TypeScript/Parser")
SPEC = Path("lean/Spec/TypeScript/Full")
HOST = PARSER / "full/check_view.rs"
FIXED = {
    HOST,
    PARSER / "full/check_view/layouts.rs",
    SPEC / "CheckRoles.lean",
    PROOFS / "FullCheckTags.lean",
    PROOFS / "FullCheckDirect.lean",
    PROOFS / "FullCheckOrdinary.lean",
}
SHARD = re.compile(r"FullCheckOrdinary[0-9]+[.]lean")
SCOPES = sorted(FIXED) + [PROOFS / "FullCheckOrdinary*.lean"]


def addresses(paths):
    return {p for p in paths if p in FIXED or (p.parent == PROOFS and SHARD.fullmatch(p.name))}


def installed(root):
    return addresses(p.relative_to(root) for folder in {p.parent for p in FIXED}
                     for p in (root / folder).glob("*"))


def fail(message, paths):
    if paths:
        raise ValueError(message + "\n" + "\n".join(f"  {p}" for p in sorted(paths)))


def tracked(root, wanted, compare):
    def names(*args):
        data = subprocess.check_output(["git", *args, "-z", "--", *SCOPES], cwd=root)
        return addresses(Path(os.fsdecode(row)) for row in data.split(b"\0") if row)

    index = names("ls-files", "--cached")
    fail("Obsolete layout paths still in the index. Review the deletions and stage them.", index - wanted)
    fail("Untracked layout outputs. Review and stage the generated paths.", wanted - index)
    if compare:
        fail("Layout outputs differ from the index. Review and stage the intended changes.",
             names("diff", "--no-ext-diff", "--no-renames", "--name-only"))


def export_layout(root, path):
    env = os.environ.copy()
    for key in ("GIT_DIR", "GIT_INDEX_FILE", "GIT_WORK_TREE"):
        env.pop(key, None)
    with path.open("wb") as stream:
        result = subprocess.run(
            ["lake", "env", "lean", "--run", "../tools/typescript/check_layouts/CheckLayouts.lean"],
            cwd=root / "lean", env=env, stdout=stream, check=False)
    if result.returncode:
        sys.stderr.buffer.write(path.read_bytes())
        result.check_returncode()


def render(root, sources):
    paths = set(sources)
    fail("Missing fixed layout outputs.", FIXED - paths)
    fail("Unexpected layout outputs.", paths - addresses(paths))
    if paths == FIXED:
        raise ValueError("Expected at least one ordinary layout proof shard")
    result = {}
    for rel, text in sources.items():
        data = text.encode("utf-8")
        if rel.suffix == ".rs":
            data = subprocess.check_output(
                ["rustfmt", "--edition", "2024", "--config-path", "rustfmt.toml", "--emit", "stdout"],
                cwd=root, input=data)
        if not data.endswith(b"\n") or b"\r" in data:
            raise ValueError(f"{rel}: expected LF-terminated source")
        result[rel] = data
    return result


def sync(root, expected, write):
    wanted = set(expected)
    present = installed(root)
    fail("Obsolete layout outputs. Review and remove these files before regenerating.", present - wanted)
    fail("Layout outputs must be regular files at the exact expected paths.",
         {rel for rel in wanted if (root / rel).resolve() != root / rel
          or (rel in present and not (root / rel).is_file())
          or (rel not in present and (root / rel).exists())})
    changed = sorted(rel for rel, data in expected.items()
                     if rel not in present or (root / rel).read_bytes() != data)
    if not write:
        fail("Stale or missing layout outputs. Run make ts-generate.", changed)
        tracked(root, wanted, False)
        return
    for rel in changed:
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=path.parent) as temp:
            fresh = Path(temp) / path.name
            fresh.write_bytes(expected[rel])
            fresh.replace(path)


def run(args, outputs):
    root = args.root.resolve()
    if args.index:
        present = installed(root)
        fail("Missing fixed layout outputs.", FIXED - present)
        if present == FIXED:
            raise ValueError("No ordinary layout proof shards installed")
        tracked(root, present, True)
        return
    with tempfile.TemporaryDirectory() as temp:
        path = args.export
        if path is None:
            path = Path(temp) / "layouts.json"
            export_layout(root, path)
        sources, rows = outputs(root, path)
        expected = render(root, sources)
    if args.out is None:
        sync(root, expected, args.write)
        return
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out / "layout_inventory.tsv").write_bytes(rows.encode("utf-8"))
    for rel, data in expected.items():
        dest = args.out / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)


def main(outputs):
    parser = argparse.ArgumentParser(description="Publish or compare checked syntax layout sources")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--export", type=Path, help="Reuse an existing Lean export for --out only")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="Prepare a new overlay and inventory outside the worktree")
    mode.add_argument("--write", action="store_true", help="Update changed generated files")
    mode.add_argument("--check", action="store_true", help="Compare generated bytes and tracked paths")
    mode.add_argument("--index", action="store_true", help="Compare installed outputs to the staged version")
    args = parser.parse_args()
    if args.export and args.out is None:
        parser.error("--export requires --out")
    try:
        run(args, outputs)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"TypeScript layouts: {error}")
