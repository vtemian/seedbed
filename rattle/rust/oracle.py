"""Compare trusted Rust 2024 examples against rustc without expanding macros."""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ACCEPT = [
    "",
    "/* /* nested */ */ // comment\n",
    "#![no_std]\nmod inner { pub(super) use a::{self, b as c, d::*}; }",
    "pub(crate) unsafe /* gap */ mod r#match { unsafe mod inner; }",
    "unsafe mod external; fn f(){ unsafe mod here {} unsafe { work() } }",
    "unsafe fn f() {} unsafe trait T {} unsafe impl T for X {}",
    "/// docs\npub struct Δ<'a,T: ?Sized> { item: &'a T }",
    "pub(crate) struct S<T>(pub Vec<Vec<T>>); struct Empty;",
    "enum E { A, B(i32), C { a: bool }, D = 1 << 2 } union U { x: u8, y: i8 }",
    "type F = for<'a> unsafe extern \"C\" fn(&'a i32) -> *mut i32;",
    "type A<T: Iterator<Item=Vec<u8>>>=<T as Iterator>::Item;",
    "trait T: Sized { type Item; const N: usize; fn next(&mut self) -> Self::Item; }",
    "impl<T: Send> From<T> for X<T> where T: Copy { fn from(v:T)->Self { X(v) } }",
    "static mut X:u8 = 0; const A:[u8; 1 << 3] = [0; 8];",
    "unsafe extern \"C\" { safe fn f(); static X: u8; }",
    "extern crate core as c; use ::core::fmt::{self, Write as _};",
    "macro_rules! id { ($v:expr) => { $v } } m!{[(a, b)]}",
    "async fn f(){ let g = move |x:i32| -> i32 {x+1}; async move { g(2) }.await }",
    "pub fn f<const N: usize>(a: &[u8;N])->usize { a.iter().map(|&x| x as usize).sum() }",
    "fn f(){ let Some(x) = y else {return}; if let Ok(z) = x && z>1 { go(z) } }",
    "fn f(){ 'outer: for n in 0..10 { while x { break 'outer; } } loop {break;} }",
    "fn f(){ match v { Some(x) if x>0 => x, 0..=4 | 9 => {} _ => return } }",
    "fn f(){ let x = P { x, y: (a,b), ..p }; f::<T>(x)?[1..=4].0.1 }",
    "fn f(){ a >>= 1; b = !a && x != 0 || y <= 3; p = &raw const q; }",
    "fn f(){ let r#gen = 0xff_u8; let café = 1.0e-3f32; /* ok */ }",
    "fn f(){ let x = r##\"#🌿\"##; let a=br\"\\n\"; let b=cr#\"xy\"#; }",
]
REJECT = [
    "fn () {}", "fn f(x:) {}", "pub mod {}", "impl X { fn f() }", "use a::{b c};",
    "struct X {f:}", "type T = Vec<Vec<u8>;", "enum E { A B }", "m!{(]}",
    "fn f(){ let x = ; }", "fn f(){ if {} }", "fn f(){ v[1..=] }", "fn f(){ a + }",
    "fn f(){ match x { x =>, } }", "fn f(){ f() g() }", "fn f(){ for i 0..2 {} }",
    "fn f(){ a < b < c }", "fn f(){ |a:| a }", "fn f(){ let r#self = 3; }",
    "async trait T {}", "async static X: u8 = 1;", "/* unfinished", "const N: u8 = 0b12;",
    "unsafe pub mod m {}", "unsafe mod {}", "unsafe mod m", "unsafe mod m();",
]
LITERALS = [
    r'"\u{1_f980}"', r"'\u{D800}'", r"'\u{}'", r'"\x80"', r"b'\xff'", r"b'\u{0}'",
    "b'é'", 'br"é"', r'r"\q"', r'c"\xff"', r'c"\0"', r'"\qz"', r'"\u{0___}"',
    r'"\u{_0}"', r'"\xag"', r'r#"\n"#', r'c"\u{0}"', r'c"\x00"', r'br"\u{0}"',
    r'"\u{110000}"', r"'\x7f'", r"b'\x80'", r"b'\\'", r'"\\"', r'b"\u{1}"',
    "'\t'", '"\\\r\n x"', 'cr"\0"', '"a\rb"', "'\\''", '"a\\"b"',
]
ITEMS = {
    "Mod": 132, "ExternCrate": 133, "Use": 134, "MacroDef": 136, "MacCall": 136,
    "Struct": 142, "Union": 143, "Enum": 144, "TyAlias": 145, "Fn": 148,
    "Impl": 150, "Trait": 151, "ForeignMod": 152, "Const": 153, "Static": 154,
}
SPAN = r"<anon>:(\d+):(\d+): (\d+):(\d+)"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def compiler(source, mode):
    result = subprocess.run(
        ["rustc", "+1.96.0", "--edition=2024", mode, "--error-format=json", "-"],
        input=source.encode(), env=dict(os.environ, RUSTC_BOOTSTRAP="1"),
        capture_output=True, timeout=30,
    )
    if result.returncode == 0:
        return result.stdout.decode()
    diagnostics = [json.loads(line) for line in result.stderr.splitlines()]
    require(result.returncode == 1 and any(
        d.get("level") == "error" and d.get("spans") for d in diagnostics
    ), result.stderr[:500])
    return None


def reference(source, expected):
    ok = compiler(source, "-Zparse-crate-root-only") is not None
    require(expected is None or expected == ok, ("unexpected rustc result", source))
    if not ok:
        return None
    lines = source.split("\n")
    starts = [0]
    for line in lines:
        starts.append(starts[-1] + len(line.encode()) + 1)

    def span(match, offset):
        a, b, c, d = map(int, match.groups())
        def byte(i, j):
            row = i - offset
            return starts[row] + len(lines[row][:j - 1].encode())
        return [byte(a, b), byte(c, d)]

    wrapped = compiler("tokens!{\n" + source + "\n}", "-Zunpretty=ast-tree")
    stream = wrapped.split("tokens: TokenStream(", 1)[1]
    tokens = sorted(span(m, 2) for m in re.finditer(r"(?m)^\s*(?:span|open|close): " + SPAN, stream))
    ast = compiler(source, "-Zunpretty=ast-tree")
    items = []
    for item in re.split(r"(?m)^        Item \{", ast)[1:]:
        kind = re.search(r"(?m)^            kind: (\w+)", item)[1]
        bounds = re.search(r"(?m)^            span: " + SPAN, item)
        items.append([ITEMS[kind], *span(bounds, 1)])
    return [tokens, items]


def read_rows(driver, path, width, *flags):
    result = subprocess.run([driver, path, *flags], capture_output=True, timeout=10)
    require(result.returncode in (0, 1), (driver, result.stdout[:100], result.stderr[:200]))
    if result.returncode == 1:
        match = re.fullmatch(rb"error ([1-9]|1[0-3]) (\d+)\n", result.stdout)
        require(match and int(match[2]) <= path.stat().st_size, result.stdout[:100])
        return [], (int(match[1]), int(match[2]))
    data = [list(map(int, row.split())) for row in result.stdout.splitlines()]
    require(data and all(len(row) == width for row in data), driver)
    return data, None


def validate_tree(tree, size):
    require(tree[-2:] == [[1, size, size, len(tree)-2], [128, 0, size, 0]], "root")
    for i, (_, a, b, first) in enumerate(tree):
        require(0 <= first <= i and 0 <= a <= b <= size, i)


def compare(path, drivers, source, answer):
    data = source.encode()
    path.write_bytes(data)
    size = len(data)
    tokens, error = read_rows(drivers[0], path, 3)
    require(error is None, ("token driver", error))
    require(tokens[-1] == [1, size, size], "EOF")
    end = 0
    for kind, a, b in tokens[:-1]:
        require(kind != 1 and end == a < b <= size, (a, b))
        end = b
    require(end == size, "missing bytes")
    tree, error = read_rows(drivers[1], path, 4)
    if answer is None:
        require(error is not None and error[0] != 6, ("expected syntax rejection", error))
        return tokens
    require(error is None, ("unexpected rejection", error))
    require([t[1:] for t in tokens if t[0] > 6] == answer[0], "token spans")
    validate_tree(tree, size)
    items = []
    i = len(tree) - 3
    while i >= 0:
        if tree[i][0] != 130:
            items.append(tree[i][:3])
        i = tree[i][3] - 1
    require(items[::-1] == answer[1], (items[::-1], answer[1]))
    return tokens


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reference", action="store_true")
    mode.add_argument("--stdin", action="store_true")
    parser.add_argument("drivers", nargs="*")
    args = parser.parse_args()
    require(len(args.drivers) == (0 if args.reference else 2), "expected tokens and tree paths")
    cases = [(s, True) for s in ACCEPT] + [(s, False) for s in REJECT]
    cases += [("const X: A = " + s + ";", None) for s in LITERALS]
    answers = json.load(sys.stdin) if args.stdin else [reference(s, ok) for s, ok in cases]
    if args.reference:
        json.dump(answers, sys.stdout)
        return
    with tempfile.TemporaryDirectory() as folder:
        accepted = 0
        for (source, _), answer in zip(cases, answers, strict=True):
            try:
                compare(Path(folder) / "case.rs", args.drivers, source, answer)
            except Exception as error:
                raise ValueError(source) from error
            accepted += answer is not None
    print(f"Matched {accepted} files and {len(cases)-accepted} rejections against rustc 1.96.0")


if __name__ == "__main__":
    main()
