from __future__ import annotations

import argparse
import ast
import os
import subprocess
import sys
import time
from pathlib import Path

from corpus_ast import corpus

ROOT = Path(__file__).resolve().parent.parent
BENCH = ROOT / "target" / "release" / "examples" / "bench"
REPETITIONS = 7


def run_seedbed(binary: Path, paths: list[Path]) -> tuple[list[Path], int, int, list[list[int]]]:
    done = subprocess.run(
        [str(binary), str(REPETITIONS)],
        input="\n".join(str(path) for path in paths),
        capture_output=True,
        text=True,
        check=True,
    )
    accepted: list[Path] = []
    scalars: dict[str, int] = {}
    reps: list[list[int]] = []
    for line in done.stdout.splitlines():
        fields = line.split("\t")
        if fields[0] == "accepted":
            accepted.append(Path(fields[1]))
        elif fields[0] == "rep":
            reps.append([int(field) for field in fields[1:]])
        else:
            scalars[fields[0]] = int(fields[1])
    return accepted, scalars["bytes"], scalars["tokens"], reps


def run_python(sources: list[bytes]) -> float:
    best = float("inf")
    for _ in range(REPETITIONS):
        started = time.perf_counter()
        for source in sources:
            ast.parse(source)
        best = min(best, time.perf_counter() - started)
    return best


def rate(amount: int, seconds: float) -> str:
    return f"{amount / seconds / 1e6:8.2f}"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=BENCH)
    binary = parser.parse_args().binary
    paths = corpus()
    accepted, size, tokens, reps = run_seedbed(binary, paths)
    stages = [min(rep[index] for rep in reps) / 1e9 for index in range(4)]
    python_seconds = run_python([path.read_bytes() for path in accepted])
    load = " ".join(f"{value:.1f}" for value in os.getloadavg()) if hasattr(os, "getloadavg") else "unavailable"
    print(f"benchmark binary {binary}")
    print(f"python {sys.version.split()[0]}, {len(paths)} files listed, {len(accepted)} accepted by seedbed")
    print(f"{size / 1e6:.2f} MB, {tokens / 1e6:.2f} M tokens, best of {REPETITIONS}, load {load}")
    print(f"{'stage':<26}{'ms':>10}{'MB/s':>10}{'Mtokens/s':>12}")
    names = ["tokenize", "parse", "check", "tokenize + parse_checked"]
    for name, seconds in zip(names, stages, strict=True):
        print(f"{name:<26}{seconds * 1e3:>10.1f}{rate(size, seconds):>10}{rate(tokens, seconds):>12}")
    print(f"{'python ast.parse':<26}{python_seconds * 1e3:>10.1f}{rate(size, python_seconds):>10}{'':>12}")
    print(f"seedbed whole / python: {stages[3] / python_seconds:.3f}, python / seedbed whole: {python_seconds / stages[3]:.1f}x")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
