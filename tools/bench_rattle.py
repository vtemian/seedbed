from __future__ import annotations

import statistics
import sys
from pathlib import Path

from bench import BENCH, REPETITIONS, ROOT, run_seedbed
from corpus_ast import corpus

RATTLE = ROOT / "rattle/bazel-bin/bench"
ROUNDS = 6
STAGES = ("tokenize", "parse", "check", "tokenize + parse_checked")


def measure(paths: list[Path]) -> tuple[int, int, int, dict[Path, list[float]]]:
    samples: dict[Path, list[list[int]]] = {BENCH: [], RATTLE: []}
    reference = None
    for index in range(ROUNDS):
        order = (BENCH, RATTLE) if index % 2 == 0 else (RATTLE, BENCH)
        for binary in order:
            accepted, size, tokens, reps = run_seedbed(binary, paths)
            if not accepted or len(reps) != REPETITIONS or any(len(row) != len(STAGES) for row in reps):
                raise SystemExit(f"incomplete benchmark output from {binary}")
            if reference is None:
                reference = accepted, size, tokens
            elif reference != (accepted, size, tokens):
                raise SystemExit("accepted paths, byte count or token count changed between runs")
            samples[binary].append([min(stage) for stage in zip(*reps, strict=True)])
    times = {
        binary: [statistics.median(stage) / 1e6 for stage in zip(*rows, strict=True)]
        for binary, rows in samples.items()
    }
    return len(accepted), size, tokens, times


def main() -> int:
    if sys.version_info[:2] != (3, 14):
        raise SystemExit("run tools/bench_rattle.py with python3.14")
    paths = corpus()
    files, size, tokens, times = measure(paths)
    print(f"Python {sys.version.split()[0]}, {files}/{len(paths)} files, {size} bytes, {tokens} tokens")
    print(f"Median of {ROUNDS} alternating rounds, best of {REPETITIONS} in each round")
    print(f"{'stage':<26}{'Rust ms':>11}{'Rattle ms':>12}{'Rattle/Rust':>14}")
    for stage, rust, rattle in zip(STAGES, times[BENCH], times[RATTLE], strict=True):
        print(f"{stage:<26}{rust:>11.2f}{rattle:>12.2f}{rattle/rust:>13.3f}x")
    return 0


if __name__ == "__main__":
    sys.exit(main())
