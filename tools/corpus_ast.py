from __future__ import annotations

import ast
import sys
import sysconfig
import time
import unicodedata
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from corpus_tokens import not_utf8
from diff_ast import REFUSED_EXIT, expected, first_difference, run

STDLIB = Path(sysconfig.get_path("stdlib"))
EXCLUDED = {"site-packages"}
MATCHING = "match"
REFUSED_BY_BOTH = "refused by both"
NOT_UTF8 = "refused by design, not utf-8"
DIFFERENT = "different"
ORDER = [MATCHING, REFUSED_BY_BOTH, NOT_UTF8, DIFFERENT]


def corpus() -> list[Path]:
    paths = STDLIB.rglob("*.py")
    return sorted(path for path in paths if EXCLUDED.isdisjoint(path.relative_to(STDLIB).parts))


def python_tree(source: bytes) -> list[str] | None:
    try:
        return expected(source)
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return None


def refusal_class(source: bytes, python_refuses: bool, code: int, output: str) -> tuple[str, str]:
    if python_refuses:
        return (REFUSED_BY_BOTH, "") if code == REFUSED_EXIT else (DIFFERENT, f"seedbed exits {code}")
    if code == REFUSED_EXIT and not_utf8(source):
        return NOT_UTF8, ""
    return DIFFERENT, f"python accepts, seedbed exits {code}: {output.strip()}"


def classify(path: Path) -> tuple[str, str]:
    source = path.read_bytes()
    want = python_tree(source)
    done = run(path)
    if want is None or done.returncode != 0:
        return refusal_class(source, want is None, done.returncode, done.stdout)
    have = [unicodedata.normalize("NFKC", line) for line in done.stdout.splitlines()]
    found = first_difference(want, have)
    return (MATCHING, "") if found is None else (DIFFERENT, found)


def main() -> int:
    started = time.monotonic()
    paths = corpus()
    with ProcessPoolExecutor() as pool:
        results = list(pool.map(classify, paths, chunksize=8))
    counts = Counter(name for name, _ in results)
    for path, (name, detail) in zip(paths, results, strict=True):
        if name != MATCHING:
            print(f"{path.relative_to(STDLIB)}: {name}{f', {detail}' if detail else ''}")
    summary = ", ".join(f"{counts[name]} {name}" for name in ORDER)
    elapsed = time.monotonic() - started
    print(f"{len(paths)} files under {STDLIB}: {summary}, in {elapsed:.0f} s")
    return 1 if counts[DIFFERENT] else 0


if __name__ == "__main__":
    sys.exit(main())
