from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / "target" / "pgo"
EXE = ".exe" if os.name == "nt" else ""


def rustc_print(name: str) -> str:
    return subprocess.check_output(["rustc", "--print", name], cwd=ROOT, text=True).strip()


def profdata_tool() -> Path:
    tool = Path(rustc_print("target-libdir")).parent / "bin" / f"llvm-profdata{EXE}"
    if not tool.is_file():
        subprocess.run(["rustup", "component", "add", "llvm-tools-preview"], cwd=ROOT, check=True)
    if not tool.is_file():
        raise RuntimeError(f"cannot find the active Rust toolchain's {tool.name} at {tool}")
    return tool


def environment(flag: str) -> dict[str, str]:
    env = os.environ.copy()
    env.pop("RUSTFLAGS", None)
    env.pop("LLVM_PROFILE_FILE", None)
    env["CARGO_ENCODED_RUSTFLAGS"] = flag
    return env


def cargo(host: str, target: Path, flag: str, args: list[str]) -> None:
    command = ["cargo", *args, "--locked", "--release", "--target", host, "--target-dir", target]
    subprocess.run(command, cwd=ROOT, env=environment(flag), check=True)


def exercise(target: Path, host: str, paths: list[Path]) -> str:
    if not paths:
        raise RuntimeError("empty PGO training corpus")
    bench = target / host / "release" / "examples" / f"bench{EXE}"
    result = subprocess.run(
        [bench, "0"],
        input="".join(f"{path}\n" for path in paths),
        stdout=subprocess.PIPE,
        encoding="utf-8",
        env=environment(""),
        check=True,
    )
    lines = result.stdout.splitlines()
    accepted = {line.removeprefix("accepted\t") for line in lines if line.startswith("accepted\t")}
    for path in paths:
        if str(path) not in accepted:
            raise RuntimeError(f"training input unreadable or rejected by parse_checked: {path}")
    totals = dict(line.split("\t", 1) for line in lines if not line.startswith("accepted\t"))
    if totals.get("files") != str(len(paths)) or any(not int(totals.get(k, 0)) for k in ("bytes", "tokens")):
        raise RuntimeError("empty or incomplete PGO training corpus")
    return result.stdout


def build(host: str, work: Path, paths: list[Path], test: bool) -> None:
    tool = profdata_tool()
    raw = work / "raw"
    raw.mkdir()
    example = ["build", "--package", "seedbed_python", "--example", "bench"]
    cargo(host, work, f"-Cprofile-generate={raw}", example)
    training = exercise(work, host, paths)
    if not any(raw.glob("*.profraw")):
        raise RuntimeError("the instrumented benchmark produced no profiles")
    profile = work / "release.profdata"
    subprocess.run([tool, "merge", "-o", profile, raw], check=True)
    flag = f"-Cprofile-use={profile}"
    cargo(host, TARGET, flag, ["build", "--workspace", "--lib", "--bins", "--examples"])
    if exercise(TARGET, host, paths) != training:
        raise RuntimeError("PGO build changed accepted training inputs or totals")
    if test:
        cargo(host, TARGET, flag, ["test", "--workspace", "--all-features", "--quiet"])
    print(f"PGO release for {host} trained on {len(paths)} Python files")
    print(TARGET / host / "release")


def main() -> None:
    parser = argparse.ArgumentParser(description="Build a native profile-guided Seedbed release")
    parser.add_argument("--test", action="store_true", help="run the Rust tests with the same profile")
    args = parser.parse_args()
    paths = sorted((ROOT / "tools").glob("*.py"))
    TARGET.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=TARGET) as work:
        build(rustc_print("host-tuple"), Path(work), paths, args.test)


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
        sys.exit(f"PGO build failed: {error}")
