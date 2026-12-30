import argparse

from inventory import OUT, PRODUCTIONS, ROOT, SNAPSHOTS, SYMBOLS, pinned

TARGET = ROOT / "lean/Spec/PHP/Full/Rules.lean"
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


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    data = render().encode()
    if parser.parse_args().write:
        TARGET.write_bytes(data)
    elif TARGET.read_bytes() != data:
        raise SystemExit("PHP grammar drift, run make php-generate")


if __name__ == "__main__":
    main()
