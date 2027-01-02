import os
import subprocess
import sys
from pathlib import Path

from oracle import Diagnostic, diagnostic, tokens
from reference import ROOT

DRIVER = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")) / "debug/examples/rust_words"
GAPS = [" ", "\r\n", "/*λ*/", "\u2028"]
WORDS = [
    "_", "_1", "fn", "self", "Self", "gen", "union", "true", "λ9a", "Δa\u0301",
    "_𐐀\u0301", "a\u200cb", "a\u200db", "café", "cafe\u0301", "変数名",
    "\U00011db0", "\U00033479", "a\U000e01ef", "fn_δ𐐀9a\u0301",
]


def word_probes():
    for gap in GAPS:
        prefix = "\ufeff#!λ\r\n"
        source = prefix + gap.join(WORDS)
        data = source.encode()
        start = len(prefix.encode())
        expected = []
        for word in WORDS:
            end = start + len(word.encode())
            expected.append(("word", start, end))
            start = end + len(gap.encode())
        visible = tokens(source, shebang=True)
        if visible != expected:
            raise ValueError(f"rustc returned {visible!r} for {source!r}, expected {expected!r}")
        for _, a, b in visible:
            yield data, a, b
            yield data, b, b
            for i in range(a + 1, b):
                if 128 <= data[i] < 192:
                    yield data, i, i


def name_probes():
    for char, valid in [
        ("\u200c", "a\u200cb"), ("\u200d", "a\u200db"), ("\u309b", "か\u3099"),
    ]:
        source = f"fn {char}(){{}}"
        error = Diagnostic(f"unknown start of token: \\u{{{ord(char):x}}}", None, ((3, 6),))
        actual = diagnostic(source)
        if actual != error:
            raise ValueError(f"rustc gave {actual!r} for {source!r}, expected {error!r}")
        yield source.encode(), 3, 3
        source = f"fn {valid}(){{}}"
        if diagnostic(source) is not None:
            raise ValueError(f"rustc rejected {source!r}")
        end = 3 + len(valid.encode())
        if tokens(source)[1] != ("word", 3, end):
            raise ValueError(f"unexpected name span in {source!r}")
        yield source.encode(), 3, end


def local_probes():
    for s in ["9", "\u0301", "\U0003347a", "😀"]:
        yield s.encode(), 0, 0
    for tail in ["😀".encode(), b"#fn", b'"', b"\0", b"\xc0\x80", b"\xf0\x90\x80"]:
        yield "Δa\u0301".encode() + tail, 0, 5
    yield b"r#fn", 0, 1
    yield b"", 0, 0
    yield b"x", 2 * sys.maxsize + 1, 2 * sys.maxsize + 1


def raw_probes():
    prefix = "\ufeff//λ\r\nfn "
    start = len(prefix.encode())
    pairs = [("_", "1"), ("crate", "X"), ("self", "\u200d"), ("Self", "\u0301"), ("super", "π")]
    for name, _ in pairs:
        src = prefix + "r#" + name + "(){}"
        stop = start + 2 + len(name.encode())
        expected = Diagnostic(f"`{name}` cannot be a raw identifier", None, ((start, stop),))
        actual = diagnostic(src)
        if actual != expected:
            raise ValueError(f"rustc gave {actual!r} for {src!r}, expected {expected!r}")
        yield src.encode(), start, f"reserved {stop}"
    names = [name + part for name, part in pairs]
    for name in [*names, "fn", "gen", "true", "union", "λ9", "cafe\u0301", "𐐀"]:
        src = prefix + "r#" + name + "(){}"
        stop = start + 2 + len(name.encode())
        if diagnostic(src) is not None or tokens(src)[1] != ("raw_word", start, stop):
            raise ValueError(f"unexpected rustc name or parse error in {src!r}")
        yield src.encode(), start, f"raw_word {stop}"
    for src in [b"", b"r", b"x#fn", b"r#", b"r#9", b"r##foo", b'r#"x"#', b"r#\xff", b"r#\xc2"]:
        yield src, 0, "miss"
    yield b"r#_", 3, "miss"
    yield b"r#_", 2 * sys.maxsize + 1, "miss"
    yield b"r#crate\xff", 0, "reserved 7"
    yield b"r#fn#", 0, "raw_word 4"


def main():
    cases = [*word_probes(), *name_probes(), *local_probes()]
    if (len(WORDS), len(GAPS), len(cases)) != (20, 4, 311):
        raise ValueError("incomplete Rust identifier coverage")
    raw = list(raw_probes())
    if len(raw) != 30:
        raise ValueError("incomplete Rust raw identifier coverage")
    requests = "".join(" ".join(map(str, (pos, *src))) + "\n" for src, pos, _ in cases)
    requests += "".join("raw " + " ".join(map(str, (pos, *src))) + "\n" for src, pos, _ in raw)
    rust = subprocess.check_output([DRIVER], input=requests, text=True, timeout=30)
    lean = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../tools/rust/Words.lean"],
        cwd=ROOT / "lean", input=requests, text=True, timeout=120,
    )
    for (src, pos, end), r, l in zip(cases + raw, rust.splitlines(), lean.splitlines(), strict=True):
        if r != str(end) or l != str(end):
            raise ValueError(f"at {pos} in {src!r}, Rust gave {r}, Lean gave {l}, expected {end}")
    print(f"Rust and Lean agreed on {len(cases)} word probes, including "
          f"{len(GAPS) * len(WORDS)} rustc spans and three pairs of function names")
    print(f"Rust and Lean agreed on {len(raw)} raw probes, including "
          "12 rustc spans and five reserved name diagnostics")


if __name__ == "__main__":
    main()
