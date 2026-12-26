from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

import diff_ast
import diff_tokens
from corpus_ast import corpus

ROOT = Path(__file__).resolve().parent.parent
REFERENCE = ROOT / "target/debug/examples"
RATTLE = ROOT / "rattle/bazel-bin/python"


def dump(binary: Path, path: Path, *args: str) -> tuple[int, bytes, bytes]:
    result = subprocess.run([binary, path, *args], capture_output=True, timeout=60, check=False)
    if result.returncode not in (0, 1):
        raise SystemExit(f"{binary} exited {result.returncode} on {path}\n{result.stderr[:500]!r}")
    return result.returncode, result.stdout, result.stderr


def first_difference(left: bytes, right: bytes) -> str:
    limit = min(len(left), len(right))
    offset = next((i for i in range(limit) if left[i] != right[i]), limit)
    return f"byte {offset}, Rust {left[offset:offset+80]!r}, Rattle {right[offset:offset+80]!r}"


def compare(binary: Path, paths: list[Path], *args: str) -> None:
    name = " ".join((binary.name, *args))
    if not paths:
        raise SystemExit(f"no inputs for {name}")
    for path in paths:
        expected = dump(REFERENCE / binary.stem, path)
        actual = dump(binary, path, *args)
        if expected[0] != actual[0]:
            raise SystemExit(f"{name} on {path} exited {actual[0]}, expected {expected[0]}")
        for label, left, right in zip(("stdout", "stderr"), expected[1:], actual[1:], strict=True):
            if left != right:
                raise SystemExit(f"{name} {label} differs on {path} at {first_difference(left, right)}")
    print(f"{name} matched the Rust reference on {len(paths)} files")


def counts(binary: Path, paths: list[Path]) -> list[str]:
    sources = "".join(f"{path}\n" for path in paths)
    result = subprocess.run(
        [binary, "1"], input=sources, text=True, capture_output=True, timeout=120, check=True
    )
    lines = result.stdout.splitlines()
    times = lines[-1].split("\t") if lines else []
    if len(times) != 5 or times[0] != "rep" or not all(item.isdecimal() for item in times[1:]):
        raise SystemExit(f"missing stage timings from {binary}")
    return lines[:-1]


def main() -> int:
    parser = argparse.ArgumentParser(description="Compare Seedbed's Rattle and Rust executables.")
    parser.add_argument("--corpus", action="store_true", help="use Python's standard library")
    parser.add_argument("--bin-dir", type=Path, default=RATTLE)
    builds = parser.add_mutually_exclusive_group()
    builds.add_argument("--whole", action="store_const", const=".whole", dest="suffix",
                        help="check the whole-program O3 binaries")
    builds.add_argument("--calls", action="store_const", const=".calls", dest="suffix",
                        help="check the O3 binaries built with a call profile")
    args = parser.parse_args()
    if sys.version_info[:2] != (3, 14):
        raise SystemExit("run tools/diff_rattle.py with python3.14")
    if args.corpus:
        tokens = trees = corpus()
    else:
        tokens = sorted(diff_tokens.FIXTURES.glob("*.py")) + sorted(diff_tokens.REJECTS.glob("*.py"))
        trees = diff_ast.selected(diff_ast.FIXTURES, "") + diff_ast.selected(diff_ast.REJECTS, "")
    suffix = args.suffix or ""
    compare(args.bin_dir / f"tokens{suffix}", tokens)
    compare(args.bin_dir / f"tokens{suffix}", tokens, "--batched")
    compare(args.bin_dir / f"tree{suffix}", trees)
    compare(args.bin_dir / f"tree{suffix}", trees, "--owned")
    if counts(REFERENCE / "bench", trees) != counts(args.bin_dir / f"bench{suffix}", trees):
        raise SystemExit("benchmark inputs or counts differ")
    print("bench matched the accepted paths, file count, bytes and tokens")
    return 0


if __name__ == "__main__":
    sys.exit(main())
