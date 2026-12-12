from __future__ import annotations

import io
import sys
import sysconfig
import time
import token
import tokenize
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from diff_tokens import (
    LEX_ERROR_EXIT,
    expected,
    line_starts,
    line_texts,
    offset,
    run,
    token_differences,
)

STDLIB = Path(sysconfig.get_path("stdlib"))
EXCLUDED = {"site-packages"}
UTF8_NAMES = {"utf-8", "utf-8-sig", "utf8"}
DECLARATION_LINES = 2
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
    return encoding.lower() not in UTF8_NAMES


def first_bad_byte(source: bytes) -> int | None:
    try:
        source.decode("utf-8")
    except UnicodeDecodeError as error:
        return error.start
    return None


def declared_name(source: bytes) -> range:
    starts = line_starts(source)
    for index in range(min(DECLARATION_LINES, len(starts) - 1)):
        line = source[starts[index] : starts[index + 1]]
        match = tokenize.cookie_re.match(line)
        if match:
            return range(starts[index] + match.start(1), starts[index] + match.end(1))
        if not tokenize.blank_re.match(line):
            break
    return range(0)


def encoding_problem(source: bytes, refusal: int) -> bool:
    return refusal == first_bad_byte(source) or refusal in declared_name(source)


def tokenize_failure(source: bytes) -> SyntaxError | tokenize.TokenError | None:
    try:
        list(tokenize.tokenize(io.BytesIO(source).readline))
    except (SyntaxError, tokenize.TokenError) as error:
        return error
    return None


def compile_failure(source: bytes, path: Path) -> SyntaxError | ValueError | None:
    try:
        compile(source, str(path), "exec")
    except (SyntaxError, ValueError) as error:
        return error
    return None


def error_line(error: Exception | None) -> int | None:
    if isinstance(error, tokenize.TokenError):
        return error.args[1][0]
    if isinstance(error, SyntaxError):
        return error.lineno
    return None


def seedbed_line(source: bytes, refusal: int) -> int:
    return len((source[:refusal] + b"x").splitlines())


def refused_alike(source: bytes, path: Path, error: Exception, refusal: int) -> bool:
    lines = {error_line(error), error_line(compile_failure(source, path))} - {None, 0}
    at_end = isinstance(error, tokenize.TokenError) and refusal == len(source)
    return not lines or at_end or seedbed_line(source, refusal) in lines


def not_a_token(info: tokenize.TokenInfo) -> bool:
    if info.type == tokenize.NAME:
        return not info.string.isidentifier()
    if info.type == tokenize.OP:
        return info.string not in token.EXACT_TOKEN_TYPES
    return info.type == tokenize.ERRORTOKEN


def invalid_token_at(source: bytes, refusal: int) -> bool:
    starts = line_starts(source)
    texts = line_texts(source)
    infos = tokenize.tokenize(io.BytesIO(source).readline)
    return any(
        offset(starts, texts, info.start, len(source)) == refusal and not_a_token(info)
        for info in infos
    )


def compile_refuses_lexically(source: bytes, path: Path, refusal: int) -> bool:
    line = error_line(compile_failure(source, path))
    return line == seedbed_line(source, refusal) and invalid_token_at(source, refusal)


def refused(source: bytes, path: Path, refusal: int) -> tuple[str, str]:
    error = tokenize_failure(source)
    if error is not None and refused_alike(source, path, error, refusal):
        return REFUSED_BY_BOTH, ""
    if error is not None:
        return DIFFERENT, f"tokenize refuses on line {error_line(error)}, seedbed error {refusal}"
    if not_utf8(source) and encoding_problem(source, refusal):
        return NOT_UTF8, ""
    if not_utf8(source):
        return DIFFERENT, f"not utf-8, seedbed error {refusal} outside the encoding problem"
    if compile_refuses_lexically(source, path, refusal):
        return COMPILE_REFUSES, ""
    return DIFFERENT, f"tokenize accepts, seedbed error {refusal}"


def accepted(source: bytes, output: str) -> tuple[str, str]:
    if tokenize_failure(source) is not None:
        return DIFFERENT, "tokenize refuses, seedbed accepts"
    if not_utf8(source):
        return DIFFERENT, "not utf-8, seedbed accepts"
    rows = token_differences(expected(source), output.splitlines())
    return (DIFFERENT, rows[0]) if rows else (MATCHING, "")


def classify(path: Path) -> tuple[str, str]:
    source = path.read_bytes()
    result = run(path)
    if result.returncode == 0:
        return accepted(source, result.stdout)
    if result.returncode != LEX_ERROR_EXIT:
        return DIFFERENT, f"seedbed exits {result.returncode}"
    return refused(source, path, int(result.stdout.split()[-1]))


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
