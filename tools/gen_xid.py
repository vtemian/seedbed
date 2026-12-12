from __future__ import annotations

import sys
from collections.abc import Callable
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / "crates" / "seedbed_python" / "src" / "lexer" / "xid.rs"
LAST_CODE_POINT = 0x10FFFF
CHUNK = 100


def is_start(code: int) -> bool:
    return chr(code).isidentifier()


def is_continue(code: int) -> bool:
    return ("a" + chr(code)).isidentifier()


def ranges(test: Callable[[int], bool]) -> list[tuple[int, int]]:
    found: list[tuple[int, int]] = []
    for code in range(LAST_CODE_POINT + 1):
        if not test(code):
            continue
        if found and found[-1][1] == code - 1:
            found[-1] = (found[-1][0], code)
        else:
            found.append((code, code))
    return found


def literal(code: int) -> str:
    digits = f"{code:X}"
    groups = []
    while len(digits) > 4:
        groups.insert(0, digits[-4:])
        digits = digits[:-4]
    groups.insert(0, digits)
    return "0x" + "_".join(groups)


def chunk(name: str, rows: list[tuple[int, int]]) -> str:
    lines = [f"const {name}: [(u32, u32); {len(rows)}] = ["]
    lines += [f"    ({literal(low)}, {literal(high)})," for low, high in rows]
    lines.append("];")
    return "\n".join(lines) + "\n"


def table(name: str, rows: list[tuple[int, int]]) -> str:
    chunks = [rows[index : index + CHUNK] for index in range(0, len(rows), CHUNK)]
    lines = [f"pub(super) fn {name.lower()}(code: u32) -> &'static [(u32, u32)] {{"]
    for index in range(len(chunks) - 1):
        keyword = "if" if index == 0 else "} else if"
        lines.append(f"    {keyword} code < {literal(chunks[index + 1][0][0])} {{")
        lines.append(f"        &{name}_{index}")
    lines += ["    } else {", f"        &{name}_{len(chunks) - 1}", "    }", "}"]
    parts = [chunk(f"{name}_{index}", part) for index, part in enumerate(chunks)]
    return "\n".join(lines) + "\n\n" + "\n".join(parts)


def render() -> str:
    start = table("XID_START", ranges(is_start))
    rest = table("XID_CONTINUE", ranges(is_continue))
    return start + "\n" + rest


def main() -> int:
    if sys.version_info[:2] != (3, 14):
        print("run tools/gen_xid.py with python3.14")
        return 1
    TARGET.write_text(render())
    return 0


if __name__ == "__main__":
    sys.exit(main())
