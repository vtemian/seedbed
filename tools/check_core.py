from __future__ import annotations

import argparse
import re
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

BANNED_WORDS = {
    "unsafe": "no unsafe code",
    "dyn": "no trait objects: use an enum and match",
    "Fn": "no closures or function traits: use a plain fn or an enum",
    "FnMut": "no closures or function traits: use a plain fn or an enum",
    "FnOnce": "no closures or function traits: use a plain fn or an enum",
    "async": "no async code",
    "await": "no async code",
    "assert": "no assertions: return an error value, state the invariant in Lean",
    "assert_eq": "no assertions: return an error value, state the invariant in Lean",
    "assert_ne": "no assertions: return an error value, state the invariant in Lean",
    "debug_assert": "no assertions: return an error value, state the invariant in Lean",
    "debug_assert_eq": "no assertions: return an error value, state the invariant in Lean",
    "debug_assert_ne": "no assertions: return an error value, state the invariant in Lean",
    "macro_rules": "no macros: write the code out",
}
CLOSURE_PREDECESSORS = {"(", ",", "=", "{", ";", ">", "return", "move"}
TOKEN = re.compile(
    r"""
    (?P<skip>\s+)
  | (?P<comment>//[^\n]*|/\*.*?\*/)
  | (?P<string>b?r(?P<hashes>\#*)".*?"(?P=hashes)|b?"(?:\\.|[^"\\])*")
  | (?P<char>b?'(?:\\[^\n]*?|[^'\\\n])')
  | (?P<life>'[A-Za-z_][A-Za-z0-9_]*)
  | (?P<word>[A-Za-z_][A-Za-z0-9_]*)
  | (?P<number>[0-9][A-Za-z0-9_.]*)
  | (?P<punct>.)
    """,
    re.VERBOSE | re.DOTALL,
)


@dataclass(frozen=True)
class Token:
    kind: str
    text: str
    line: int


@dataclass(frozen=True)
class Finding:
    path: str
    line: int
    text: str


def tokenize(source: str) -> list[Token]:
    tokens: list[Token] = []
    line = 1
    for match in TOKEN.finditer(source):
        kind = match.lastgroup or "punct"
        text = match.group()
        if kind == "hashes":
            kind = "string"
        if kind != "skip":
            tokens.append(Token(kind, text, line))
        line += text.count("\n")
    return tokens


def texts(tokens: list[Token], start: int, count: int) -> list[str]:
    return [token.text for token in tokens[start : start + count]]


def item_end(tokens: list[Token], start: int) -> int:
    depth = 0
    index = start
    while index < len(tokens):
        text = tokens[index].text
        if text == "{":
            depth += 1
        elif text == "}":
            depth -= 1
            if depth == 0:
                return index + 1
        elif text == ";" and depth == 0:
            return index + 1
        index += 1
    return index


def drop_test_items(tokens: list[Token]) -> tuple[list[Token], list[Token]]:
    kept: list[Token] = []
    other_cfg: list[Token] = []
    index = 0
    while index < len(tokens):
        if texts(tokens, index, 7) == ["#", "[", "cfg", "(", "test", ")", "]"]:
            index = item_end(tokens, index + 7)
            continue
        token = tokens[index]
        if token.kind == "word" and token.text in ("cfg", "cfg_attr"):
            other_cfg.append(token)
        kept.append(token)
        index += 1
    return kept, other_cfg


def is_for_loop(tokens: list[Token], index: int) -> bool:
    cursor = index + 1
    while cursor < len(tokens) and tokens[cursor].text not in ("{", ";"):
        if tokens[cursor].text == "in":
            return True
        cursor += 1
    return False


def opens(tokens: list[Token], index: int) -> str | None:
    token = tokens[index]
    following = tokens[index + 1] if index + 1 < len(tokens) else None
    if token.text == "fn" and following is not None and following.kind == "word":
        return "fn"
    if token.text in ("while", "loop"):
        return "loop"
    if token.text == "for" and is_for_loop(tokens, index):
        return "loop"
    return None


def loops_in_current_fn(stack: list[str]) -> int:
    count = 0
    for kind in reversed(stack):
        if kind == "fn":
            break
        if kind == "loop":
            count += 1
    return count


def check_tokens(path: str, tokens: list[Token]) -> list[Finding]:
    findings: list[Finding] = []
    code, other_cfg = drop_test_items([token for token in tokens if token.kind != "comment"])
    for token in other_cfg:
        findings.append(Finding(path, token.line, "no conditional compilation except #[cfg(test)]"))
    stack: list[str] = []
    pending: str | None = None
    for index, token in enumerate(code):
        previous = code[index - 1].text if index > 0 else "("
        if token.kind == "word":
            if token.text in BANNED_WORDS:
                findings.append(Finding(path, token.line, f"`{token.text}`: {BANNED_WORDS[token.text]}"))
            if token.text == "use" and "fn" in stack:
                findings.append(Finding(path, token.line, "imports go at the top of the file, not inside a function"))
            pending = opens(code, index) or pending
        elif token.kind == "life" and (previous in ("break", "continue") or texts(code, index + 1, 1) == [":"]):
            if previous in ("break", "continue") or opens(code, index + 2) == "loop":
                findings.append(Finding(path, token.line, f"loop label {token.text}: Aeneas cannot translate labelled jumps"))
        elif token.text == "|" and previous in CLOSURE_PREDECESSORS:
            findings.append(Finding(path, token.line, "no closures: use a plain fn or an explicit loop"))
        elif token.text == ";" and pending == "fn":
            pending = None
        elif token.text == "{":
            if pending == "loop" and loops_in_current_fn(stack) > 0:
                findings.append(Finding(path, token.line, "loop inside a loop: move the inner loop into its own function"))
            stack.append(pending or "block")
            pending = None
        elif token.text == "}" and stack:
            stack.pop()
    return findings


def check_comments(path: str, tokens: list[Token]) -> list[Finding]:
    return [Finding(path, token.line, "no comments: say it with names and types") for token in tokens if token.kind == "comment"]


def check_manifest(path: Path, shown: str) -> tuple[list[Finding], bool]:
    manifest = tomllib.loads(path.read_text())
    findings: list[Finding] = []
    if manifest.get("lints", {}).get("workspace") is not True:
        findings.append(Finding(shown, 1, "missing `[lints] workspace = true`"))
    verified = manifest.get("package", {}).get("metadata", {}).get("seedbed", {}).get("verified") is True
    if not verified:
        return findings, False
    for table in ("dependencies", "build-dependencies"):
        for name in manifest.get(table, {}):
            findings.append(Finding(shown, 1, f"verified crate depends on `{name}`: it may use only core and alloc"))
    if (path.parent / "build.rs").exists():
        findings.append(Finding(shown, 1, "verified crate has a build script"))
    return findings, True


def check_crate(crate: Path, root: Path) -> list[Finding]:
    findings, verified = check_manifest(crate / "Cargo.toml", str((crate / "Cargo.toml").relative_to(root)))
    sources = {str(path.relative_to(root)): tokenize(path.read_text()) for path in sorted(crate.rglob("*.rs"))}
    for shown, tokens in sources.items():
        findings.extend(check_comments(shown, tokens))
    if not verified:
        return findings
    lib = crate / "src" / "lib.rs"
    if not lib.exists() or "#![no_std]" not in lib.read_text():
        findings.append(Finding(str(lib.relative_to(root)), 1, "verified crate must declare #![no_std]"))
    inside = str((crate / "src").relative_to(root)) + "/"
    for shown, tokens in sources.items():
        if shown.startswith(inside):
            findings.extend(check_tokens(shown, tokens))
    return findings


def check_toolchain(root: Path) -> list[Finding]:
    pinned = tomllib.loads((root / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    if not re.fullmatch(r"\d+\.\d+\.\d+|nightly-\d{4}-\d{2}-\d{2}", pinned):
        return [Finding("rust-toolchain.toml", 1, f"toolchain `{pinned}` is not pinned to an exact version")]
    return []


def run(root: Path) -> list[Finding]:
    findings = check_toolchain(root)
    for manifest in sorted((root / "crates").glob("*/Cargo.toml")):
        findings.extend(check_crate(manifest.parent, root))
    return findings


def main() -> int:
    parser = argparse.ArgumentParser(description="Structural checks that clippy cannot express.")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    findings = run(parser.parse_args().root.resolve())
    for finding in findings:
        print(f"{finding.path}:{finding.line}: {finding.text}")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
