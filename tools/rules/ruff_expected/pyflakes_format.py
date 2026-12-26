from __future__ import annotations

from ruff_difference import Difference, Predicate

DELIMITERS = ("PERCENT SIGN", "LEFT CURLY BRACKET", "RIGHT CURLY BRACKET")


def named_delimiter(difference: Difference) -> bool:
    source = difference.source.read_text(encoding="utf-8-sig")
    line = source.split("\n")[difference.line - 1].upper()
    return any(f"\\N{{{name}}}" in line for name in DELIMITERS)


NAMED: dict[str, Predicate] = {"a-delimiter-written-by-name": named_delimiter}

EXPECTED: dict[str, dict[str, Predicate]] = {
    "percent-format-positional-count-mismatch": NAMED,
    "percent-format-unsupported-format-character": NAMED,
    "string-dot-format-invalid-format": NAMED,
}
