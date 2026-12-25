from __future__ import annotations

import argparse
import json
import os
import resource
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import workloads
from bench_rattle import STAGES, measure


def library(root: Path) -> list[Path]:
    paths = sorted(path for path in root.rglob("*.py") if "site-packages" not in path.parts)
    if not paths:
        raise SystemExit(f"no Python files under {root}")
    return paths


def peak_kib(binary: Path, paths: list[Path]) -> int:
    floor = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    with tempfile.TemporaryFile() as listing:
        listing.write("".join(f"{path}\n" for path in paths).encode())
        listing.seek(0)
        child = subprocess.Popen([binary, "1"], stdin=listing, stdout=subprocess.DEVNULL)
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
    if child.returncode:
        raise SystemExit(f"{binary} exited {child.returncode}")
    if usage.ru_maxrss <= floor:
        raise SystemExit("the peak is hidden by the benchmark script's own memory")
    return usage.ru_maxrss


def stripped_bytes(binary: Path) -> int:
    with tempfile.TemporaryDirectory() as folder:
        copy = Path(folder) / "bench"
        shutil.copyfile(binary, copy)
        subprocess.run(["strip", copy], check=True)
        return copy.stat().st_size


def compare(corpora: dict[str, list[Path]], rust: Path, rattle: Path, cpus: list[int]) -> list[dict]:
    rows = []
    for name, paths in corpora.items():
        for cpu in cpus:
            os.sched_setaffinity(0, {cpu})
            files, size, tokens, times = measure(paths, rust, rattle)
            if name != "library" and files != len(paths):
                raise SystemExit(f"workload {name} was refused")
            left, right = times[rust].stages_ms, times[rattle].stages_ms
            rows.append({"corpus": name, "cpu": cpu, "files": files, "bytes": size, "tokens": tokens,
                         "rust_ms": left, "rattle_ms": right})
    return rows


def table(rows: list[dict]) -> str:
    lines = [f"{'corpus':<14}{'CPU':>4}{'Rust MB/s':>11}{'Rattle MB/s':>13}"
             + "".join(f"{name:>10}" for name in ("tokenize", "parse", "check", "whole"))]
    for row in rows:
        ratios = [b / a for a, b in zip(row["rust_ms"], row["rattle_ms"], strict=True)]
        speeds = [row["bytes"] / row[key][-1] / 1000 for key in ("rust_ms", "rattle_ms")]
        lines.append(f"{row['corpus']:<14}{row['cpu']:>4}{speeds[0]:>11.1f}{speeds[1]:>13.1f}"
                     + "".join(f"{ratio:>10.3f}" for ratio in ratios))
    return "\n".join(lines)


def main() -> int:
    if sys.platform != "linux" or sys.version_info[:2] != (3, 14):
        raise SystemExit("run tools/perf/builds.py on Linux with python3.14")
    parser = argparse.ArgumentParser(description="Compare matched Rust and Rattle builds of Seedbed")
    parser.add_argument("--pair", nargs=3, action="append", required=True, metavar=("NAME", "RUST", "RATTLE"))
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--cpu", type=int, nargs="+", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    paths = library(args.library.resolve())
    report = {"python": sys.version.split()[0], "stages": STAGES, "pairs": {}}
    with tempfile.TemporaryDirectory() as folder:
        shapes = {name: [path] for name, path in workloads.write(Path(folder)).items()}
        for name, *files in args.pair:
            rust, rattle = (Path(file).resolve(strict=True) for file in files)
            rows = compare({"library": paths} | shapes, rust, rattle, args.cpu)
            memory = [peak_kib(binary, paths) for binary in (rust, rattle)]
            size = [stripped_bytes(binary) for binary in (rust, rattle)]
            report["pairs"][name] = {"rows": rows, "peak_kib": memory, "stripped_bytes": size}
            print(f"{name}: Rattle / Rust by stage\n{table(rows)}")
            print(f"peak memory KiB, Rust {memory[0]}, Rattle {memory[1]}")
            print(f"stripped bytes, Rust {size[0]}, Rattle {size[1]}\n")
    report["load"] = os.getloadavg()
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
