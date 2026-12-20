from __future__ import annotations

import json
import os
import subprocess
from collections.abc import Iterator
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def probes() -> Iterator[tuple[bytes, int]]:
    for first in range(256):
        lead = bytes([first])
        yield lead, 0
        yield b"x" + lead + b"\x80\x80\x80", 1
    for first in [0xC0, 0xC1, 0xC2, 0xDF, 0xE0, 0xE1, 0xED, 0xEF, 0xF0, 0xF1, 0xF4, 0xF5]:
        width = 2 if first < 0xE0 else 3 if first < 0xF0 else 4
        tail = b"\x80" * (width - 2)
        for second in range(256):
            yield bytes([first, second]) + tail, 0
    for prefix in [b"\xe0\xa0", b"\xed\x9f", b"\xf0\x90", b"\xf4\x8f"]:
        for byte in range(256):
            yield prefix + bytes([byte]), 0
            if prefix[0] >= 0xF0:
                yield prefix + bytes([byte, 0xBF]), 0
                yield prefix + bytes([0xBF, byte]), 0
    for scalar in [0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFEFF, 0xFFFF, 0x10000, 0x10FFFF]:
        encoded = chr(scalar).encode()
        for end in range(len(encoded) + 1):
            yield encoded[:end], 0
    for src in [
        b"", b"\x00", "\ufeffa\x00é中🍐".encode(), b"/*\x80*/", b"//\xed\xa0\x80\n",
        b"/*\x00*/\xc2", b"\xffx", b"a\xc2\xa2\xe2\x82\xac\xf4\x90\x80\x80",
    ]:
        for pos in range(len(src) + 2):
            yield src, pos
    mixed = "é中🍐a".encode()
    yield mixed, 0
    yield b"\xff" + mixed, 1
    yield mixed * 64 + b"\xe2\x82", 0
    yield b"x" + mixed * 64 + b"\x80" + mixed, 1


def expected(src: bytes, pos: int) -> str:
    if pos > len(src):
        return f"none\tinvalidPosition:{pos}\tinvalidPosition:{pos}"
    if pos == len(src):
        return "none\teof\tok"
    suffix = src[pos:]
    try:
        text = suffix.decode("utf-8")
        status = "ok"
    except UnicodeDecodeError as error:
        status = f"invalidUtf8:{pos + error.start}"
        if error.start == 0:
            return f"none\t{status}\t{status}"
        text = suffix[:error.start].decode("utf-8")
    value = ord(text[0])
    width = len(text[0].encode("utf-8"))
    return f"{value}:{width}\t{value}:{pos + width}\t{status}"


def run(name: str, command: list[str], cwd: Path, requests: list[str]) -> list[str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    data = "\n".join(requests) + "\n"
    output = subprocess.check_output(command, cwd=cwd, input=data, text=True, env=env, timeout=60)
    rows = output.splitlines()
    if len(rows) != len(requests) or not output.endswith("\n"):
        raise ValueError(f"{name} returned {len(rows)} rows, expected {len(requests)} newline-terminated rows")
    return rows


def compare(name: str, command: list[str], cwd: Path, cases: list[tuple[bytes, int]]) -> None:
    rows = run(name, command, cwd, [" ".join(map(str, (pos, *src))) for src, pos in cases])
    for (src, pos), row in zip(cases, rows, strict=True):
        want = expected(src, pos)
        if row != want:
            raise ValueError(f"{name} at byte {pos} of {src!r} returned {row!r}, expected {want!r}")


def malformed_files() -> Iterator[tuple[str, bytes, int]]:
    deep = b"(" * 100 + b"x" + b")" * 100 + b";"
    contexts = [
        (b"", b""), (b"x;//", b"\n"), ("/*🍐\x00".encode(), b"*/\xff"),
        (b"/x", b"/;"), (b") ", b""), (deep, b""),
    ]
    for bad in [
        b"\x80", b"\xff", b"\xc2", b"\xe2\x82", b"\xf0\x90\x80", b"\xe2A\x80",
        b"\xc0\x80", b"\xe0\x80\x80", b"\xf0\x80\x80\x80", b"\xed\xa0\x80", b"\xf4\x90\x80\x80",
    ]:
        for prefix, suffix in contexts:
            src = prefix + bad + suffix
            try:
                src.decode("utf-8")
            except UnicodeDecodeError as error:
                for mode in ("ts", "tsx"):
                    yield mode, src, error.start
            else:
                raise ValueError(f"Expected invalid UTF-8 in {src!r}")


def compare_files(driver: Path) -> None:
    files = list(malformed_files())
    lean = ["lake", "env", "lean", "--run", "../tools/typescript/TreeProbe.lean"]
    for rule, options in [("run_file", []), ("run_checks", ["--checks", "--depth", "0"])]:
        for name, command, cwd, fields in [
            ("Lean", lean + options, ROOT / "lean", []),
            ("Rust", [str(driver), "rule"], ROOT, [rule, 0]),
        ]:
            requests = [" ".join(map(str, (mode, *fields, *src))) for mode, src, _ in files]
            rows = run(name, command, cwd, requests)
            for (mode, src, offset), row in zip(files, rows, strict=True):
                want = {"error": "invalidUtf8", "offset": offset}
                if json.loads(row) != want:
                    raise ValueError(f"{name} {rule} {mode} on {src!r} returned {row!r}, expected {want}")
    print(f"{len(files)} malformed files agree between Lean, Rust and Python before parsing and checks")


if __name__ == "__main__":
    cases = list(dict.fromkeys(probes()))
    lean = ["lake", "env", "lean", "--run", "../tools/typescript/ScanProbe.lean", "utf8"]
    compare("Lean", lean, ROOT / "lean", cases)
    driver = ROOT / "target/debug/examples" / ("ts_scan.exe" if os.name == "nt" else "ts_scan")
    compare("Rust", [str(driver), "utf8"], ROOT, cases)
    print(f"{len(cases)} UTF-8 probes agree between Lean, Rust and Python")
    compare_files(driver)
