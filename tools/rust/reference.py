import argparse
import hashlib
import html
import json
import re
import subprocess
import tomllib
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCES = ROOT / "crates/seedbed_rust/grammar/sources.tsv"
VERSION = "1.96.0"
SNAPSHOT = "a74fbbe15ec991998d72c0a64903940f0fadb3643b58b49b63480591bb3601b2"
SECTIONS = {
    "lexer": 75, "items": 55, "attributes": 18, "types": 21, "patterns": 29,
    "miscellaneous": 9, "macros": 14, "configuration": 12, "expressions": 74,
    "paths": 17, "statements": 3, "assembly": 16,
}
PRODUCTION = 'class="grammar-text grammar-production" id="grammar-'
SUMMARY = re.compile(PRODUCTION + r'summary-(\w+)".*? → (.*?)</p>')
CHAPTER = re.compile(PRODUCTION + r'(\w+)"')
REFERENCE = re.compile(r'href="#grammar-summary-([^"]*)"')
LITERAL = re.compile(r'<span class="grammar-literal">(.*?)</span>')
TOKEN = re.compile(
    r'<span class="grammar-(?:literal|comment)">.*?</span>|<sub\b.*?</sub>|'
    r'<sup>.*?</sup>|<a href="#grammar-summary-\w+">.*?</a>|<[^>]+>|[^<()|]+|[()|]'
)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_snapshot(data: bytes) -> None:
    if digest(data) != SNAPSHOT:
        raise ValueError(f"unexpected Rust Reference inventory {digest(data)}, run make rust-reference")


def has_content(fragment: str) -> bool:
    stripped = re.sub(r'<span class="grammar-comment">.*?</span>', "", fragment)
    return bool(html.unescape(re.sub("<[^>]+>", "", stripped)).strip())


def alternatives(rhs: str) -> list[tuple[str, str]]:
    tokens = TOKEN.findall(rhs)
    if "".join(tokens) != rhs:
        raise ValueError(f"unrecognized grammar markup in {rhs}")
    groups = [[]]
    stack = [(0, 0)]
    for i, token in enumerate(tokens):
        group, start = stack[-1]
        if token == "(":
            stack.append((len(groups), i + 1))
            groups.append([])
        elif token in ("|", ")"):
            groups[group].append("".join(tokens[start:i]))
            if token == ")":
                stack.pop()
                if not stack:
                    raise ValueError("unmatched closing group")
            else:
                stack[-1] = (group, i + 1)
    if len(stack) != 1:
        raise ValueError("unclosed grammar group")
    groups[0].append("".join(tokens[stack[0][1]:]))
    result = []
    for i, choices in enumerate(groups):
        if not all(has_content(choice) for choice in choices):
            raise ValueError("empty grammar alternative")
        if i and len(choices) == 1:
            continue
        prefix = f"g{i}." if i else ""
        for n, choice in enumerate(choices, 1):
            result.append((f"{prefix}{n}", choice))
    return result


def productions(summary: str) -> dict[str, tuple[str, str]]:
    groups = re.split(r'<h2 id="([^"]+)-summary">', summary)
    rules = {}
    for section, body in zip(groups[1::2], groups[2::2], strict=True):
        for name, rhs in SUMMARY.findall(body):
            if name in rules:
                raise ValueError(f"duplicate production {name}")
            rules[name] = (section, rhs)
    if len(rules) != summary.count(PRODUCTION + "summary-"):
        raise ValueError("unrecognized production header")
    if missing := set(REFERENCE.findall(summary)) - rules.keys():
        raise ValueError(f"unknown productions {sorted(missing)}")
    return rules


def chapters(root: Path) -> dict[str, str]:
    sources = {}
    for path in sorted(root.rglob("*.html")):
        if path.name in ("print.html", "grammar.html"):
            continue
        for name in CHAPTER.findall(path.read_text()):
            if name in sources:
                raise ValueError(f"duplicate chapter definition {name}")
            sources[name] = f"{path.relative_to(root).as_posix()}#grammar-{name}"
    return sources


def render(root: Path) -> str:
    rules = productions((root / "grammar.html").read_text())
    counts = Counter(section for section, _ in rules.values())
    if counts != SECTIONS:
        raise ValueError(f"unexpected production counts {counts}")
    sources = chapters(root)
    if changed := rules.keys() ^ sources.keys():
        raise ValueError(f"summary and chapters disagree on {sorted(changed)}")
    rows = ["id\tsection\tsource\treferences\tliterals\tsha256"]
    for name, (section, rhs) in rules.items():
        for ordinal, choice in alternatives(rhs):
            refs = ",".join(REFERENCE.findall(choice)) or "-"
            literals = [html.unescape(s) for s in LITERAL.findall(choice)]
            fingerprint = digest(" ".join(choice.split()).encode())
            rows.append("\t".join((f"{name}.{ordinal}", section, sources[name], refs,
                                   json.dumps(literals, ensure_ascii=False), fingerprint)))
    return "\n".join(rows) + "\n"


def reference() -> Path:
    version = subprocess.check_output(["rustc", "-V"], text=True).split()[1]
    if version != VERSION:
        raise SystemExit(f"expected rustc {VERSION}, found {version}")
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
    root = Path(sysroot) / "share/doc/rust/html/reference"
    if not (root / "grammar.html").is_file():
        raise SystemExit(f"install the Reference with rustup component add rust-docs --toolchain {VERSION}")
    return root


def main() -> None:
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--compare", action="store_true")
    args = parser.parse_args()
    with (ROOT / "rust-toolchain.toml").open("rb") as file:
        if tomllib.load(file)["toolchain"]["channel"] != VERSION:
            raise SystemExit("review the Rust Reference inventory against the new toolchain")
    if args.write:
        data = render(reference()).encode()
        SOURCES.parent.mkdir(exist_ok=True)
        SOURCES.write_bytes(data)
    else:
        data = SOURCES.read_bytes()
        if args.compare and data != render(reference()).encode():
            raise SystemExit("Rust Reference differs from sources.tsv")
        check_snapshot(data)
    print(f"Rust {VERSION} Reference, {sum(SECTIONS.values())} rules, {len(data.splitlines()) - 1} alternatives")
    if args.write:
        print(digest(data))


if __name__ == "__main__":
    main()
