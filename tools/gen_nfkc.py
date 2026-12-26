from __future__ import annotations

import sys
import unicodedata
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / "crates" / "seedbed_python_ast" / "src" / "nfkc" / "table.rs"
LAST_CODE_POINT = 0x10FFFF
HANGUL_SYLLABLES = range(0xAC00, 0xD7A4)


def identifier_characters() -> list[str]:
    codes = (code for code in range(LAST_CODE_POINT + 1) if code not in HANGUL_SYLLABLES)
    return [chr(code) for code in codes if ("a" + chr(code)).isidentifier()]


def decompositions(characters: list[str]) -> list[tuple[str, str]]:
    pairs = ((one, unicodedata.normalize("NFKD", one)) for one in characters)
    return [(one, parts) for one, parts in pairs if one != parts]


def compositions(characters: list[str]) -> list[tuple[str, str, str]]:
    found = []
    for one in characters:
        parts = unicodedata.decomposition(one).split()
        if len(parts) == 2 and not parts[0].startswith("<") and unicodedata.normalize("NFC", one) == one:
            first, second = (chr(int(part, 16)) for part in parts)
            found.append((first, second, one))
    return sorted(found)


def classes(characters: list[str]) -> list[tuple[str, str, int]]:
    found: list[tuple[str, str, int]] = []
    for one in characters:
        combining = unicodedata.combining(one)
        if combining == 0:
            continue
        if found and ord(found[-1][1]) == ord(one) - 1 and found[-1][2] == combining:
            found[-1] = (found[-1][0], one, combining)
        else:
            found.append((one, one, combining))
    return found


def escaped(text: str) -> str:
    return "".join(one if one.isascii() else f"\\u{{{ord(one):x}}}" for one in text)


def table(name: str, kind: str, rows: list[str]) -> str:
    lines = [f"pub(super) const {name}: &[{kind}] = &["]
    lines += [f"    ({row})," for row in rows]
    return "\n".join([*lines, "];"]) + "\n"


def render() -> str:
    characters = identifier_characters()
    parts = [
        table(
            "DECOMPOSED",
            "(char, &str)",
            [f"'{escaped(one)}', \"{escaped(parts)}\"" for one, parts in decompositions(characters)],
        ),
        table(
            "COMPOSED",
            "(char, char, char)",
            [", ".join(f"'{escaped(one)}'" for one in row) for row in compositions(characters)],
        ),
        table(
            "CLASSES",
            "(char, char, u8)",
            [f"'{escaped(low)}', '{escaped(high)}', {combining}" for low, high, combining in classes(characters)],
        ),
    ]
    return "\n".join(parts)


def main() -> int:
    if sys.version_info[:2] != (3, 14):
        print("run tools/gen_nfkc.py with python3.14")
        return 1
    TARGET.write_text(render())
    return 0


if __name__ == "__main__":
    sys.exit(main())
