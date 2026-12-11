from __future__ import annotations

import io
import subprocess
import sys
import tokenize
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BINARY = ROOT / "target" / "debug" / "examples" / "tokens"
FIXTURES = ROOT / "crates" / "seedbed_python" / "resources" / "tokens"
KINDS = {
    tokenize.NAME: "Name",
    tokenize.NUMBER: "Number",
    tokenize.NEWLINE: "Newline",
    tokenize.NL: "NonLogicalNewline",
    tokenize.INDENT: "Indent",
    tokenize.DEDENT: "Dedent",
    tokenize.COMMENT: "Comment",
    tokenize.ENDMARKER: "EndOfFile",
}
OPERATORS = {
    "(": "Lpar",
    ")": "Rpar",
    "[": "Lsqb",
    "]": "Rsqb",
    "{": "Lbrace",
    "}": "Rbrace",
    ":": "Colon",
    ",": "Comma",
    ".": "Dot",
    "+": "Plus",
    "-": "Minus",
    "*": "Star",
    "/": "Slash",
    "=": "Equal",
    "==": "EqEqual",
}


def line_starts(source: bytes) -> list[int]:
    starts = [0]
    for line in source.splitlines(keepends=True):
        starts.append(starts[-1] + len(line))
    return starts


def offset(starts: list[int], position: tuple[int, int], size: int) -> int:
    row, column = position
    if row > len(starts):
        return size
    return min(starts[row - 1] + column, size)


def kind(token: tokenize.TokenInfo) -> str:
    if token.type == tokenize.OP:
        return OPERATORS.get(token.string, f"Operator({token.string})")
    return KINDS.get(token.type, tokenize.tok_name[token.type])


def expected(source: bytes) -> list[str]:
    starts = line_starts(source)
    rows = []
    for token in tokenize.tokenize(io.BytesIO(source).readline):
        if token.type == tokenize.ENCODING:
            continue
        start = offset(starts, token.start, len(source))
        end = offset(starts, token.end, len(source))
        rows.append(f"{kind(token)} {start} {end}")
    return rows


def actual(path: Path) -> list[str]:
    result = subprocess.run([BINARY, path], capture_output=True, text=True, check=False)
    return result.stdout.splitlines()


def differences(path: Path) -> list[str]:
    want = expected(path.read_bytes())
    have = actual(path)
    rows = []
    for index in range(max(len(want), len(have))):
        left = want[index] if index < len(want) else "<missing>"
        right = have[index] if index < len(have) else "<missing>"
        if left != right:
            rows.append(f"{path.relative_to(ROOT)}: token {index}: python `{left}`, seedbed `{right}`")
    return rows


def main() -> int:
    fixtures = sorted(FIXTURES.glob("*.py"))
    rows = [row for path in fixtures for row in differences(path)]
    for row in rows:
        print(row)
    if not rows:
        print(f"{len(fixtures)} fixtures match python tokenize")
    return 1 if rows else 0


if __name__ == "__main__":
    sys.exit(main())
