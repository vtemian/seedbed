from __future__ import annotations

import os
import subprocess
import sys
import time
from pathlib import Path

from corpus import ROOT, export, projects

SEEDBED = ROOT / "target" / "release" / "seedbed"
REPETITIONS = 7
TARGETS = {"sisif": 400, "kos": 200, "helmut": 120}
PREFIX = "timings: "


def run(folder: Path) -> tuple[float, dict[str, tuple[int, str]]]:
    started = time.perf_counter()
    done = subprocess.run([SEEDBED, "check", "--timings"], cwd=folder, capture_output=True, text=True)
    wall = (time.perf_counter() - started) * 1e3
    if done.returncode not in (0, 1):
        raise SystemExit(f"seedbed check in {folder}: exit {done.returncode}\n{done.stderr}")
    lines = [line.removeprefix(PREFIX).split(" ", 3) for line in done.stderr.splitlines() if line.startswith(PREFIX)]
    return wall, {stage: (int(spent), label) for stage, spent, _, label in lines}


def main() -> int:
    print(f"seedbed check, best of {REPETITIONS}, load {' '.join(f'{value:.1f}' for value in os.getloadavg())}")
    for row in projects():
        folder = export(row)
        wall, stages = min((run(folder) for _ in range(REPETITIONS)), key=lambda found: found[0])
        target = TARGETS[row.name]
        verdict = "within" if wall <= target else "over"
        print(f"{row.name}: {wall:.1f} ms for the whole process, {verdict} the target of {target} ms")
        for stage, (spent, label) in stages.items():
            print(f"  {stage:<10}{spent / 1e3:>9.1f} ms  {label}")
    print(f"load after the runs {' '.join(f'{value:.1f}' for value in os.getloadavg())}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
