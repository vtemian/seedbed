from __future__ import annotations

import io
import keyword
import subprocess
import sys
import token
import tokenize
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BINARY = ROOT / "target" / "debug" / "examples" / "tokens"
FIXTURES = ROOT / "crates" / "seedbed_python" / "resources" / "tokens"
LEX_ERROR_EXIT = 1
REJECTS = ROOT / "crates" / "seedbed_python" / "resources" / "tokens_reject"
KINDS = {
    tokenize.NAME: "Name",
    tokenize.NUMBER: "Number",
    tokenize.STRING: "String",
    tokenize.NEWLINE: "Newline",
    tokenize.NL: "NonLogicalNewline",
    tokenize.INDENT: "Indent",
    tokenize.DEDENT: "Dedent",
    tokenize.COMMENT: "Comment",
    tokenize.ENDMARKER: "EndOfFile",
    tokenize.FSTRING_START: "FstringStart",
    tokenize.FSTRING_MIDDLE: "FstringMiddle",
    tokenize.FSTRING_END: "FstringEnd",
    tokenize.TSTRING_START: "TstringStart",
    tokenize.TSTRING_MIDDLE: "TstringMiddle",
    tokenize.TSTRING_END: "TstringEnd",
}
OPERATOR_NAMES = {
    "LPAR": "Lpar",
    "RPAR": "Rpar",
    "LSQB": "Lsqb",
    "RSQB": "Rsqb",
    "LBRACE": "Lbrace",
    "RBRACE": "Rbrace",
    "COLON": "Colon",
    "COMMA": "Comma",
    "SEMI": "Semi",
    "PLUS": "Plus",
    "MINUS": "Minus",
    "STAR": "Star",
    "SLASH": "Slash",
    "VBAR": "Vbar",
    "AMPER": "Amper",
    "LESS": "Less",
    "GREATER": "Greater",
    "EQUAL": "Equal",
    "DOT": "Dot",
    "PERCENT": "Percent",
    "EQEQUAL": "EqEqual",
    "NOTEQUAL": "NotEqual",
    "LESSEQUAL": "LessEqual",
    "GREATEREQUAL": "GreaterEqual",
    "TILDE": "Tilde",
    "CIRCUMFLEX": "Circumflex",
    "LEFTSHIFT": "LeftShift",
    "RIGHTSHIFT": "RightShift",
    "DOUBLESTAR": "DoubleStar",
    "PLUSEQUAL": "PlusEqual",
    "MINEQUAL": "MinEqual",
    "STAREQUAL": "StarEqual",
    "SLASHEQUAL": "SlashEqual",
    "PERCENTEQUAL": "PercentEqual",
    "AMPEREQUAL": "AmperEqual",
    "VBAREQUAL": "VbarEqual",
    "CIRCUMFLEXEQUAL": "CircumflexEqual",
    "LEFTSHIFTEQUAL": "LeftShiftEqual",
    "RIGHTSHIFTEQUAL": "RightShiftEqual",
    "DOUBLESTAREQUAL": "DoubleStarEqual",
    "DOUBLESLASH": "DoubleSlash",
    "DOUBLESLASHEQUAL": "DoubleSlashEqual",
    "AT": "At",
    "ATEQUAL": "AtEqual",
    "RARROW": "Rarrow",
    "ELLIPSIS": "Ellipsis",
    "COLONEQUAL": "ColonEqual",
    "EXCLAMATION": "Exclamation",
}
OPERATORS = {
    text: OPERATOR_NAMES[token.tok_name[kind]] for text, kind in token.EXACT_TOKEN_TYPES.items()
}
KEYWORDS = {word: f"Kw{word[0].upper()}{word[1:]}" for word in keyword.kwlist}
MIDDLES = {"FstringMiddle", "TstringMiddle"}
BRACES = {ord("{"), ord("}")}
BYTE_ORDER_MARK = b"\xef\xbb\xbf"
MARKED_ENCODING = "utf-8-sig"


def line_starts(source: bytes) -> list[int]:
    starts = [len(BYTE_ORDER_MARK) if source.startswith(BYTE_ORDER_MARK) else 0]
    for line in source.removeprefix(BYTE_ORDER_MARK).splitlines(keepends=True):
        starts.append(starts[-1] + len(line))
    return starts


def line_texts(source: bytes) -> list[str]:
    lines = source.removeprefix(BYTE_ORDER_MARK).splitlines(keepends=True)
    return [line.decode("utf-8") for line in lines]


def offset(starts: list[int], texts: list[str], position: tuple[int, int], size: int) -> int:
    row, column = position
    if row > len(starts):
        return size
    text = texts[row - 1] if row <= len(texts) else ""
    return min(starts[row - 1] + len(text[:column].encode("utf-8")), size)


def kind(info: tokenize.TokenInfo) -> str:
    if info.type == tokenize.OP:
        return OPERATORS.get(info.string, f"Operator({info.string})")
    if info.type == tokenize.NAME:
        return KEYWORDS.get(info.string, "Name")
    return KINDS.get(info.type, tokenize.tok_name[info.type])


def skipped_brace(source: bytes, end: int, following: int) -> bool:
    return end < following and source[end] in BRACES and source[end - 1] == source[end]


def joined_middles(source: bytes, rows: list[tuple[str, int, int]]) -> list[tuple[str, int, int]]:
    rows = [row for row in rows if row[0] not in MIDDLES or row[1] < row[2]]
    joined: list[tuple[str, int, int]] = []
    for index, (name, start, end) in enumerate(rows):
        following = rows[index + 1][1] if index + 1 < len(rows) else len(source)
        if name in MIDDLES and skipped_brace(source, end, following):
            end += 1
        if name in MIDDLES and joined and joined[-1][0] == name and joined[-1][2] == start:
            start = joined.pop()[1]
        joined.append((name, start, end))
    return joined


def expected(source: bytes) -> list[str]:
    starts = line_starts(source)
    texts = line_texts(source)
    rows = []
    if tokenize.detect_encoding(io.BytesIO(source).readline)[0] == MARKED_ENCODING:
        rows.append(("ByteOrderMark", 0, len(BYTE_ORDER_MARK)))
    for info in tokenize.tokenize(io.BytesIO(source).readline):
        if info.type == tokenize.ENCODING:
            continue
        start = offset(starts, texts, info.start, len(source))
        end = offset(starts, texts, info.end, len(source))
        rows.append((kind(info), start, end))
    return [f"{name} {start} {end}" for name, start, end in joined_middles(source, rows)]


def run(path: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run([BINARY, path], capture_output=True, text=True, check=False)


def actual(path: Path) -> list[str]:
    return run(path).stdout.splitlines()


def python_refuses(source: bytes, path: Path) -> bool:
    try:
        list(tokenize.tokenize(io.BytesIO(source).readline))
        compile(source, str(path), "exec")
    except (SyntaxError, tokenize.TokenError):
        return True
    return False


def refusals(path: Path) -> list[str]:
    rows = []
    name = path.relative_to(ROOT)
    if not python_refuses(path.read_bytes(), path):
        rows.append(f"{name}: python accepts it")
    code = run(path).returncode
    if code != LEX_ERROR_EXIT:
        rows.append(f"{name}: seedbed exits {code}, not the lex error exit {LEX_ERROR_EXIT}")
    return rows


def token_differences(want: list[str], have: list[str]) -> list[str]:
    rows = []
    for index in range(max(len(want), len(have))):
        left = want[index] if index < len(want) else "<missing>"
        right = have[index] if index < len(have) else "<missing>"
        if left != right:
            rows.append(f"token {index}: python `{left}`, seedbed `{right}`")
    return rows


def differences(path: Path) -> list[str]:
    rows = token_differences(expected(path.read_bytes()), actual(path))
    return [f"{path.relative_to(ROOT)}: {row}" for row in rows]


def main() -> int:
    fixtures = sorted(FIXTURES.glob("*.py"))
    rejects = sorted(REJECTS.glob("*.py"))
    rows = [row for path in fixtures for row in differences(path)]
    rows += [row for path in rejects for row in refusals(path)]
    for row in rows:
        print(row)
    if not rows:
        print(f"{len(fixtures)} fixtures match python tokenize, {len(rejects)} refused by both")
    return 1 if rows else 0


if __name__ == "__main__":
    sys.exit(main())
