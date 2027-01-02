import json
import os
import re
import subprocess
from typing import NamedTuple

from reference import VERSION

Span = tuple[int, int]
Token = tuple[str, int, int]
LOCATION = r"<anon>:(\d+):(\d+): (\d+):(\d+) \(#0\)"
QUOTED = r'"(?:[^"\\]|\\.)*"'
LEAF = re.compile(
    r"(?m)^[ ]*Token \{\s+kind: (?:(Ident|Lifetime)\(\s*" + QUOTED + r",\s+(No|Yes),\s+\)"
    r"|DocComment\(\s+(Line|Block),\s+(Inner|Outer),\s+" + QUOTED + r",\s+\)"
    r"|(Lt|Gt)),\s+span: " + LOCATION + r",\s+\},"
)
GROUP = re.compile(
    r"(?m)^[ ]*DelimSpan \{\s+open: " + LOCATION + r",\s+close: " + LOCATION +
    r",\s+\},\s+DelimSpacing \{\s+open: \w+,\s+close: \w+,\s+\},\s+"
    r"(Parenthesis|Brace|Bracket),\s+TokenStream\("
)


class Diagnostic(NamedTuple):
    message: str
    code: str | None
    primary: tuple[Span, ...]


class Function(NamedTuple):
    name: str
    item: Span
    signature: Span
    body: Span


def compiler(source: str, mode: str) -> tuple[str, Diagnostic | None]:
    data = source.encode()
    result = subprocess.run(
        ["rustc", f"+{VERSION}", "--edition=2024", mode, "--error-format=json", "-"],
        input=data, env=dict(os.environ, RUSTC_BOOTSTRAP="1"),
        capture_output=True, timeout=30,
    )
    messages = [json.loads(line) for line in result.stderr.splitlines()]
    errors = [d for d in messages if d.get("level") == "error"]
    if result.returncode == 0 and not errors:
        return result.stdout.decode(), None
    if result.returncode == 1 and errors:
        first = errors[0]
        spans = [s for s in first["spans"] if s["is_primary"]]
        if spans and all(s["file_name"] == "<anon>" and
                         0 <= s["byte_start"] <= s["byte_end"] <= len(data) for s in spans):
            return "", Diagnostic(first["message"], (first["code"] or {}).get("code"),
                                  tuple((s["byte_start"], s["byte_end"]) for s in spans))
    raise ValueError(f"unexpected rustc exit {result.returncode} with {result.stderr[:500]!r}")


def diagnostic(source: str) -> Diagnostic | None:
    return compiler(source, "-Zparse-crate-root-only")[1]


def tree(source: str) -> str:
    dump, failure = compiler(source, "-Zunpretty=ast-tree")
    if failure or not dump.startswith("Crate {"):
        raise ValueError(f"expected unexpanded syntax tree, found {failure!r}")
    return dump


class Locations:
    def __init__(self, source: str):
        cursor = 3 if source.startswith("\ufeff") else 0
        self.rows = []
        lines = source.removeprefix("\ufeff").split("\n")
        for i, line in enumerate(lines):
            row = [cursor]
            for char in line:
                cursor += len(char.encode())
                row.append(cursor)
            if line.endswith("\r") and i + 1 < len(lines):
                row.pop()
            self.rows.append(row)
            cursor += 1

    def byte(self, line: int, column: int) -> int:
        if 1 <= line <= len(self.rows) and 1 <= column <= len(self.rows[line - 1]):
            return self.rows[line - 1][column - 1]
        raise ValueError(f"invalid rustc position {(line, column)}")

    def span(self, coords: tuple[str, ...]) -> Span:
        a, b, c, d = map(int, coords)
        start, stop = self.byte(a, b), self.byte(c, d)
        if start > stop:
            raise ValueError(f"reversed rustc span {coords}")
        return start, stop


def masked(source: str, shebang: bool) -> str:
    body = source.removeprefix("\ufeff")
    if shebang:
        if not body.startswith("#!"):
            raise ValueError("missing shebang")
        body = body.partition("\n")[2]
    prefix = source[:len(source) - len(body)].encode()
    return re.sub(rb"[^\r\n]", b" ", prefix).decode() + body


def tokens(source: str, *, shebang: bool = False) -> list[Token]:
    prefix = "tokens!{\n"
    wrapped = prefix + masked(source, shebang) + "\r\n}"
    loc = Locations(wrapped)
    header, stream = re.split(r"(?m)^ +tokens: TokenStream\($", tree(wrapped))
    closing, = re.findall(r"(?m)^ +close: " + LOCATION, header)
    size = len(source.encode())
    offset = len(prefix.encode())
    last = offset + size + 2
    if loc.span(closing) != (last, last + 1):
        raise ValueError("input escaped the rustc token wrapper")
    visible = []
    for leaf, raw, form, style, angle, *coords in LEAF.findall(stream):
        if leaf:
            kind = "word" if leaf == "Ident" else "lifetime"
            if raw == "Yes":
                kind = "raw_" + kind
        elif angle:
            kind = angle.lower()
        else:
            kind = (form + "_" + style).lower()
        visible.append((kind, *loc.span(coords)))
    for match in GROUP.findall(stream):
        name = "paren" if match[-1] == "Parenthesis" else match[-1].lower()
        visible.append(("open_" + name, *loc.span(match[:4])))
        visible.append(("close_" + name, *loc.span(match[4:8])))
    leaves = re.findall(r"(?m)^ *Token\($", stream)
    groups = re.findall(r"(?m)^ *Delimited\($", stream)
    if len(visible) != len(leaves) + 2 * len(groups):
        raise ValueError("unrecognized rustc token tree")
    result = sorted(((k, a - offset, b - offset) for k, a, b in visible), key=lambda t: t[1])
    end = 0
    for _, start, stop in result:
        if not end <= start < stop <= size:
            raise ValueError(f"invalid rustc token span {(start, stop)}")
        end = stop
    return result


def empty_function(source: str) -> Function:
    ast = tree(source)
    fields = [
        (4, "attrs: [],"), (12, "attrs: [],"), (12, "kind: Fn("), (16, "kind: Inherited,"),
        (20, "defaultness: Implicit,"), (24, "params: [],"), (28, "has_where_token: false,"),
        (28, "constness: No,"), (28, "coroutine_kind: None,"), (28, "safety: Default,"),
        (28, "ext: None,"), (28, "inputs: [],"), (28, "output: Default("), (28, "stmts: [],"),
    ]
    if ast.count("\n        Item {") != 1 or any(
        "\n" + " " * indent + field + "\n" not in ast for indent, field in fields
    ):
        raise ValueError("expected a single plain function with empty parameters and body")
    loc = Locations(source)
    name, = re.findall(r"(?m)^ {20}ident: (\w+)#0,", ast)
    item, = re.findall(r"(?m)^ {12}span: " + LOCATION, ast)
    sig, = re.findall(r"(?m)^ {24}span: " + LOCATION, ast.split("sig: FnSig {", 1)[1])
    body, = re.findall(r"(?m)^ {28}span: " + LOCATION, ast.split("body: Some(", 1)[1])
    return Function(name, loc.span(item), loc.span(sig), loc.span(body))
