from __future__ import annotations

import argparse
import filecmp
import json
import subprocess
import sys
import sysconfig
import tempfile
from pathlib import Path
from statistics import median

from bench import REPETITIONS, run_seedbed
from corpus_ast import corpus

STAGES = ("tokenize", "parse", "check", "tokenize + parse_checked")
SAMPLE = ("ast.py", "tokenize.py", "collections/__init__.py", "json/decoder.py")


def timings(baseline: Path, candidate: Path, paths: list[Path]) -> tuple[list[int], list[int]]:
    expected = None
    samples = ([], [])
    for index in (0, 1, 1, 0):
        binary = (baseline, candidate)[index]
        accepted, size, tokens, reps = run_seedbed(binary, paths)
        if not accepted or size <= 0 or tokens <= 0:
            raise ValueError(f"{binary} returned an empty workload")
        if expected is None:
            expected = accepted, size, tokens
            print(f"{len(accepted)} files, {size} bytes, {tokens} tokens")
        if (accepted, size, tokens) != expected:
            raise ValueError(f"{binary} changed the accepted files, bytes or token count")
        if len(reps) != REPETITIONS or any(len(rep) != len(STAGES) or min(rep) <= 0 for rep in reps):
            raise ValueError(f"{binary} returned invalid timings")
        samples[index].extend(reps)
    print("stage                       baseline   candidate   change (median ms)")
    for i, stage in enumerate(STAGES):
        before, after = (median(row[i] for row in rows) / 1e6 for rows in samples)
        print(f"{stage:<26} {before:9.2f} {after:11.2f} {after / before - 1:+8.2%}")
    return [row[-1] for row in samples[0]], [row[-1] for row in samples[1]]


def counters(report: dict) -> dict[str, int]:
    if (report["dhatFileVersion"], report["mode"], report["tu"]) != (2, "heap", "instrs"):
        raise ValueError("expected a DHAT v2 heap profile with instruction counts")
    return {
        "allocations": sum(point["tbk"] for point in report["pps"]),
        "allocated bytes": sum(point["tb"] for point in report["pps"]),
        "instructions": report["te"],
    }


def profile(binary: Path) -> dict[str, int]:
    root = Path(sysconfig.get_path("stdlib"))
    paths = [root / name for name in SAMPLE]
    inputs = "".join(f"{path}\n" for path in paths)
    expected = [f"accepted\t{path}" for path in paths]
    totals = []
    with tempfile.TemporaryDirectory() as work:
        for reps in (0, 1):
            output = Path(work) / f"{reps}.json"
            run = subprocess.run(
                ["valgrind", "--quiet", "--tool=dhat", f"--dhat-out-file={output}", binary, str(reps)],
                input=inputs,
                stdout=subprocess.PIPE,
                encoding="utf-8",
                check=True,
            )
            lines = run.stdout.splitlines()
            if [line for line in lines if line.startswith("accepted\t")] != expected:
                raise ValueError(f"{binary} skipped a profiling input")
            if sum(line.startswith("rep\t") for line in lines) != reps:
                raise ValueError(f"{binary} did not run the requested profiling workload")
            totals.append(counters(json.loads(output.read_text())))
    startup, measured = totals
    delta = {key: value - startup[key] for key, value in measured.items()}
    if min(delta.values()) <= 0:
        raise ValueError(f"invalid profile after subtracting startup: {delta}")
    return delta


def compare(baseline: Path, candidate: Path, dhat: bool) -> int:
    identical = filecmp.cmp(baseline, candidate, shallow=False)
    if identical:
        print("Executables are byte-identical. Timing differences measure host variability.")
    before, after = timings(baseline, candidate, corpus())
    failures = []
    if not identical and min(after) > max(before):
        failures.append("every candidate end-to-end time exceeds the slowest baseline time")
    if dhat:
        reference, current = profile(baseline), profile(candidate)
        print("DHAT on four standard library files, one repetition minus startup")
        for key, value in reference.items():
            print(f"{key:<26} {value:12,d} {current[key]:12,d} {current[key] / value - 1:+8.2%}")
            if key != "instructions" and current[key] > value:
                failures.append(f"{key} increased")
    for failure in failures:
        print(f"performance regression: {failure}", file=sys.stderr)
    return int(bool(failures))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Compare Seedbed benchmark executables on the same host")
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument(
        "--dhat", action="store_true", help="measure instructions and enforce heap budgets with Valgrind"
    )
    args = parser.parse_args()
    if args.baseline.samefile(args.candidate):
        parser.error("save a separate reference executable before rebuilding")
    raise SystemExit(compare(args.baseline.resolve(), args.candidate.resolve(), args.dhat))
