import argparse
import subprocess

from inventory import OUT, PRODUCTIONS, ROOT, SNAPSHOTS, SYMBOLS, pinned

TARGET = ROOT / "lean/Spec/PHP/Full/Rules.lean"
PROJECTION = ROOT / "crates/seedbed_php/src/projection.rs"
KEYWORDS = ROOT / "crates/seedbed_php/src/keywords.rs"
OPERATORS = ROOT / "crates/seedbed_php/src/operators.rs"
WIDTH = 32


def table(name: str, columns: str) -> list[dict[str, str]]:
    data = pinned(OUT / name, SNAPSHOTS[name])
    header, *rows = data.decode().splitlines()
    if header != columns:
        raise ValueError(f"unexpected columns in {name}")
    return [dict(zip(header.split("\t"), line.split("\t"), strict=True)) for line in rows]


def groups(name: str, ty: str, values: list[str]) -> str:
    parts = []
    for i in range(0, len(values), WIDTH):
        body = ",\n   ".join(values[i:i + WIDTH])
        parts.append(f"  #[{body}]")
    return f"private def {name} : Array (Array ({ty})) := #[\n" + ",\n".join(parts) + "]\n"


def render() -> str:
    symbols = table("symbols.tsv", SYMBOLS)
    ids = {x["name"]: int(x["id"]) for x in symbols}
    rules = []
    for rule in table("productions.tsv", PRODUCTIONS):
        if int(rule["rule"]) != len(rules):
            raise ValueError("rule out of order")
        body = rule["rhs"]
        rhs = [] if body == "%empty" else [ids[x] for x in body.split(" ")]
        op = rule["percent_prec"]
        override = "none" if op == "-" else f"some {ids[op]}"
        rules.append(f"⟨{ids[rule['lhs']]}, {rhs}, {override}⟩")
    tokens = ["none"] * 413
    levels = []
    for x in symbols:
        if x["token"] == "-":
            continue
        i = ids[x["name"]]
        if i != len(levels):
            raise ValueError("terminal out of order")
        tokens[int(x["token"])] = f"some {i}"
        level = x["precedence"]
        levels.append("none" if level == "-" else f"some ⟨{level}, .{x['associativity']}⟩")
    return "\n".join([
        "import Spec.PHP.Full.Grammar\n",
        "namespace Spec.PHP.Full\n",
        groups("rules", "Production", rules),
        groups("levels", "Option Priority", levels),
        groups("tokens", "Option Nat", tokens),
        "private def lookup {α : Type} (data : Array (Array α)) (i : Nat) : Option α := do",
        f"  let part ← data[i / {WIDTH}]?",
        f"  part[i % {WIDTH}]?\n",
        "def grammar : Grammar where",
        "  rule := lookup rules",
        "  priority i := (lookup levels i).join",
        "  terminal i := (lookup tokens i).join\n",
        "end Spec.PHP.Full\n",
    ])


def projection() -> bytes:
    terminals = [row for row in table("symbols.tsv", SYMBOLS) if row["token"] != "-"]
    codes = {row["name"]: int(row["token"]) for row in terminals}
    ids = {row["name"]: int(row["id"]) for row in terminals}
    symbols = [ids["ZENDUNDEF"]] * 413
    for name, code in codes.items():
        symbols[code] = ids[name]
    for name in ("T_COMMENT", "T_DOC_COMMENT", "T_OPEN_TAG", "T_WHITESPACE"):
        symbols[codes[name]] = 255
    symbols[codes["T_OPEN_TAG_WITH_ECHO"]] = ids["T_ECHO"]
    symbols[codes["T_CLOSE_TAG"]] = ids["';'"]
    return rust(f"pub(super) const PROJECTED: [u8; {len(symbols)}] = {symbols};\n")


def keywords() -> bytes:
    words = {}
    for row in table("symbols.tsv", SYMBOLS):
        if row["token"] == "-":
            continue
        token = int(row["token"])
        if not 272 <= token <= 354 or token in (282, 327, 328, 329):
            continue
        text = row["display"].strip("\"'").lower().encode("ascii")
        words[text] = token
    words[b"die"] = words[b"exit"]
    if len(words) != 80 or any(not 2 <= len(word) <= 15 for word in words):
        raise ValueError("unexpected PHP keyword vocabulary")
    entries = sorted((int.from_bytes(word + b"\x01", "little"), token) for word, token in words.items())
    items = ",\n".join(f"(0x{key:039_x}, {token})" for key, token in entries)
    return rust(f"pub(super) const KEYWORDS: [(u128, u16); {len(entries)}] = [{items}];\n")


def operators() -> bytes:
    singles = [0] * 256
    singles[38] = 38
    codes = {}
    for row in table("symbols.tsv", SYMBOLS):
        if row["token"] == "-":
            continue
        token = int(row["token"])
        if 0 < token < 256 and token not in (34, 96):
            singles[token] = token
        elif 355 <= token <= 380 or 389 <= token <= 391 or token == 402 or 404 <= token <= 408:
            codes[row["display"].strip("\"'").encode("ascii")] = token
    codes[b"<>"] = codes[b"!="]
    if len(codes) != 36 or singles.count(0) != 230:
        raise ValueError("unexpected PHP punctuation vocabulary")
    slots = [(0, 0, 0, 0, 0)] * 74
    for text, token in codes.items():
        a, b, *tail = text
        index = (a * 64 + b) % len(slots)
        x, y, pair, third, triple = slots[index]
        if (x, y) not in ((0, 0), (a, b)) or len(tail) > 1 or (tail and triple):
            raise ValueError(f"colliding PHP operator {text!r}")
        if tail:
            third, triple = tail[0], token
        else:
            pair = token
        slots[index] = (a, b, pair, third, triple)
    return rust(
        f"pub(super) const SINGLE: [u8; 256] = {singles};\n"
        f"pub(super) const SLOTS: [(u8, u8, u16, u8, u16); {len(slots)}] = {slots};\n"
    )


def rust(source: str) -> bytes:
    return subprocess.check_output(
        ["rustfmt", "--edition", "2024", "--config-path", "rustfmt.toml", "--emit", "stdout"],
        input=source.encode(), cwd=ROOT,
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    write = parser.parse_args().write
    for path, data in [
        (TARGET, render().encode()), (PROJECTION, projection()), (KEYWORDS, keywords()), (OPERATORS, operators())
    ]:
        if write:
            path.write_bytes(data)
        elif path.read_bytes() != data:
            raise SystemExit(f"PHP grammar drift in {path.name}, run make php-generate")


if __name__ == "__main__":
    main()
