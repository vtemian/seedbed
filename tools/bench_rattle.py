from __future__ import annotations

import argparse
import resource
import statistics
import sys
from dataclasses import dataclass
from pathlib import Path

from bench import BENCH, REPETITIONS, ROOT, run_seedbed
from corpus_ast import corpus

RATTLE = ROOT / "rattle/bazel-bin/python/bench"
ROUNDS = 6
STAGES = ("tokenize", "parse", "check", "tokenize + parse_checked")


@dataclass
class Timing:
    stages_ms: list[float]
    cpu_ms: float


def child_seconds() -> float:
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def measure(paths: list[Path], rust: Path, rattle: Path) -> tuple[int, int, int, dict[Path, Timing]]:
    if rust.samefile(rattle):
        raise SystemExit("choose distinct Rust and Rattle binaries")
    samples: dict[Path, list[list[int]]] = {rust: [], rattle: []}
    cpu: dict[Path, list[float]] = {rust: [], rattle: []}
    reference = None
    for index in range(ROUNDS):
        order = (rust, rattle) if index % 2 == 0 else (rattle, rust)
        for binary in order:
            start = child_seconds()
            accepted, size, tokens, reps = run_seedbed(binary, paths)
            cpu[binary].append((child_seconds() - start) * 1000)
            if not accepted or size <= 0 or tokens <= 0 or len(reps) != REPETITIONS:
                raise SystemExit(f"incomplete benchmark output from {binary}")
            if any(len(row) != len(STAGES) or min(row) <= 0 for row in reps):
                raise SystemExit(f"incomplete benchmark output from {binary}")
            if reference is None:
                reference = accepted, size, tokens
            elif reference != (accepted, size, tokens):
                raise SystemExit("accepted paths, byte count or token count changed between runs")
            samples[binary].append([min(stage) for stage in zip(*reps, strict=True)])
    times = {
        binary: Timing(
            [statistics.median(stage) / 1e6 for stage in zip(*rows, strict=True)],
            statistics.median(cpu[binary]),
        )
        for binary, rows in samples.items()
    }
    return len(accepted), size, tokens, times


def main() -> int:
    if sys.version_info[:2] != (3, 14):
        raise SystemExit("run tools/bench_rattle.py with python3.14")
    parser = argparse.ArgumentParser(description="Compare Seedbed on the same Python standard library")
    parser.add_argument("--rust", type=Path, default=BENCH)
    parser.add_argument("--rattle", type=Path, default=RATTLE)
    args = parser.parse_args()
    rust, rattle = args.rust.resolve(), args.rattle.resolve()
    paths = corpus()
    files, size, tokens, times = measure(paths, rust, rattle)
    print(f"Rust {rust}\nRattle {rattle}")
    print(f"Python {sys.version.split()[0]}, {files}/{len(paths)} files, {size} bytes, {tokens} tokens")
    print(f"Median of {ROUNDS} alternating rounds, best of {REPETITIONS} in each round")
    print(f"{'stage':<26}{'Rust ms':>11}{'Rattle ms':>12}{'Rattle/Rust':>14}")
    for stage, left, right in zip(STAGES, times[rust].stages_ms, times[rattle].stages_ms, strict=True):
        print(f"{stage:<26}{left:>11.2f}{right:>12.2f}{right/left:>13.3f}x")
    left, right = times[rust].cpu_ms, times[rattle].cpu_ms
    print(f"Median CPU time per process including setup and all repetitions, "
          f"Rust {left:.2f} ms, Rattle {right:.2f} ms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
