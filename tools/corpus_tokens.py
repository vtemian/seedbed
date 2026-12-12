from __future__ import annotations

import io
import subprocess
import sys
import sysconfig
import time
import tokenize
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from diff_tokens import BINARY, LEX_ERROR_EXIT, expected

STDLIB = Path(sysconfig.get_path("stdlib"))
EXCLUDED = {"site-packages"}
UTF8_NAMES = {"utf-8", "utf-8-sig"}
MATCHING = "match"
REFUSED_BY_BOTH = "refused by both"
NOT_UTF8 = "refused by design, not utf-8"
COMPILE_REFUSES = "refused by design, compile refuses"
DIFFERENT = "different"
ORDER = [MATCHING, REFUSED_BY_BOTH, NOT_UTF8, COMPILE_REFUSES, DIFFERENT]


def corpus() -> list[Path]:
    paths = STDLIB.rglob("*.py")
    return sorted(path for path in paths if EXCLUDED.isdisjoint(path.relative_to(STDLIB).parts))


def not_utf8(source: bytes) -> bool:
    try:
        source.decode("utf-8")
        encoding = tokenize.detect_encoding(io.BytesIO(source).readline)[0]
    except (SyntaxError, UnicodeDecodeError):
        return True
    return encoding not in UTF8_NAMES


def python_refuses(source: bytes) -> bool:
    try:
        list(tokenize.tokenize(io.BytesIO(source).readline))
    except (SyntaxError, tokenize.TokenError):
        return True
    return False


def compile_error_line(source: bytes, path: Path) -> int | None:
    try:
        compile(source, str(path), "exec")
    except SyntaxError as error:
        return error.lineno
    except ValueError:
        return 0
    return None


def seedbed_error_line(source: bytes, output: str) -> int:
    offset = int(output.split()[-1])
    return len((source[:offset] + b"x").splitlines())


def first_difference(want: list[str], have: list[str]) -> str:
    for index in range(max(len(want), len(have))):
        left = want[index] if index < len(want) else "<missing>"
        right = have[index] if index < len(have) else "<missing>"
        if left != right:
            return f"token {index}: python `{left}`, seedbed `{right}`"
    return "same tokens"


def classify(path: Path) -> tuple[str, str]:
    source = path.read_bytes()
    result = subprocess.run([BINARY, path], capture_output=True, text=True, check=False)
    refused = result.returncode == LEX_ERROR_EXIT
    if result.returncode not in {0, LEX_ERROR_EXIT}:
        return DIFFERENT, f"seedbed exits {result.returncode}"
    if python_refuses(source):
        return (REFUSED_BY_BOTH, "") if refused else (DIFFERENT, "python refuses, seedbed accepts")
    if refused and not_utf8(source):
        return NOT_UTF8, ""
    if refused and compile_error_line(source, path) == seedbed_error_line(source, result.stdout):
        return COMPILE_REFUSES, ""
    if refused:
        return DIFFERENT, f"python accepts, seedbed {result.stdout.strip()}"
    want = expected(source)
    have = result.stdout.splitlines()
    return (MATCHING, "") if want == have else (DIFFERENT, first_difference(want, have))


def main() -> int:
    started = time.monotonic()
    paths = corpus()
    with ProcessPoolExecutor() as pool:
        results = list(pool.map(classify, paths, chunksize=8))
    counts = Counter(name for name, _ in results)
    for path, (name, detail) in zip(paths, results, strict=True):
        if name == DIFFERENT:
            print(f"{path.relative_to(STDLIB)}: {detail}")
        if name == COMPILE_REFUSES:
            print(f"{path.relative_to(STDLIB)}: {name}")
    summary = ", ".join(f"{counts[name]} {name}" for name in ORDER)
    elapsed = time.monotonic() - started
    print(f"{len(paths)} files under {STDLIB}: {summary}, in {elapsed:.0f} s")
    return 1 if counts[DIFFERENT] else 0


if __name__ == "__main__":
    sys.exit(main())
