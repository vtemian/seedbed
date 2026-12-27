"""Train a native TypeScript release on the repository's full-parser fixtures."""

from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

from tools.pgo.build import EXE, ROOT, cargo, environment, profdata_tool, rustc_print

TARGET = ROOT / "target" / "ts-pgo"
RESOURCES = Path("crates/seedbed_typescript/resources")


def training_paths() -> list[str]:
    groups = ("ast", "full", "checks", "limits")
    files = subprocess.check_output(
        ["git", "ls-files", "-z", "--", *(RESOURCES / group for group in groups)],
        cwd=ROOT, encoding="utf-8",
    )
    return sorted(path for path in files.split("\0") if path.endswith((".ts", ".tsx", ".mts", ".cts")))


def exercise(target: Path, host: str, paths: list[str]) -> list[str]:
    if not paths:
        raise RuntimeError("empty TypeScript training corpus")
    driver = target / host / "release" / "examples" / f"ts_corpus{EXE}"
    output = subprocess.check_output(
        [driver, "0"], cwd=ROOT, input="".join(f"{path}\n" for path in paths),
        encoding="utf-8", env=environment(""),
    )
    rows = output.splitlines()
    if len(rows) != len(paths):
        raise RuntimeError("incomplete TypeScript training results")
    verdicts = []
    for path, row in zip(paths, rows, strict=True):
        fields = row.split("\t", 2)
        if len(fields) != 3 or fields[0] != path or not re.fullmatch(r"ok|check(\t[0-9]+){3}", fields[2]):
            raise RuntimeError(f"unexpected training result for {path}: {row}")
        verdicts.append(fields[2])
    return verdicts


def build(host: str, work: Path, paths: list[str]) -> None:
    tool = profdata_tool()
    raw = work / "raw"
    raw.mkdir()
    args = ["build", "--package", "seedbed_typescript", "--lib", "--example", "ts_corpus"]
    cargo(host, work, f"-Cprofile-generate={raw}", args)
    training = exercise(work, host, paths)
    if not any(raw.glob("*.profraw")):
        raise RuntimeError("the instrumented TypeScript driver produced no profiles")
    profile = work / "typescript.profdata"
    subprocess.run([tool, "merge", "-o", profile, raw], check=True)
    cargo(host, TARGET, f"-Cprofile-use={profile}", args)
    final = exercise(TARGET, host, paths)
    for path, before, after in zip(paths, training, final, strict=True):
        if before != after:
            raise RuntimeError(f"PGO changed the verdict for {path}: {before} -> {after}")
    print(f"TypeScript PGO release for {host} trained on {len(paths)} files")
    print(TARGET / host / "release")


def main() -> None:
    TARGET.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=TARGET) as work:
        build(rustc_print("host-tuple"), Path(work), training_paths())


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
        sys.exit(f"TypeScript PGO build failed: {error}")
