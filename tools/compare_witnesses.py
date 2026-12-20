import json
import re

import compare_lean
import compare_proofs
import port_chunks
import port_proofs


def functions(draft):
    by_label, by_origin = {}, {}
    for path in draft.glob("SeedbedPython.Funs*.jsonl"):
        for row in port_chunks.rows(path):
            label = row["name"], "ml." + path.stem
            origin = row["lean"] or (row["sig"], row["body"])
            if label in by_label or origin in by_origin:
                raise ValueError(f"duplicate function model entry: {label}")
            by_label[label] = origin
            by_origin[origin] = label
    return by_label, by_origin


def identifier(name):
    return re.compile(r"(?<![\w'-])" + re.escape(name) + r"(?![\w'-])")


def witness(index, row, proof, source, target):
    header, separator, ty = row["sig"].partition(" :")
    if not separator or header.removeprefix("abbrev ") != "pub " + row["name"] or not ty.strip():
        raise ValueError(f"unexpected signature for {row['lean']}")
    uses = []
    for name, module in row["uses"]:
        if module.startswith(port_chunks.HOME):
            origin = source[name, module]
            mapped = compare_lean.ALIASES.get(origin, origin)
            if origin == compare_lean.RUST_BOUND and row["lean"] == compare_lean.TABLE:
                mapped = compare_lean.RATTLE_BOUND
            new, module = target[mapped]
            if new != name:
                if identifier(new).search(ty) or not identifier(name).search(ty):
                    raise ValueError(f"ambiguous helper substitution in {row['lean']}: {name} to {new}")
                ty = identifier(name).sub(new, ty)
                name = new
        uses.append([name, module])
    label = f"parity-{index}"
    return dict(name=label, kind="thm", lean="Parity." + row["lean"], sig=f"pub {label} :{ty}",
                body="", uses=uses, term=f"{label} = {proof[0]}", term_uses=[proof])


def write(reference, implementation, expected):
    source, _ = functions(reference)
    _, target = functions(implementation)
    translated = {row["lean"]: [row["name"], module]
                  for row, module in compare_proofs.proofs(implementation, expected)}
    with (implementation / "Parity.jsonl").open("xb") as file:
        file.write(port_chunks.encode({"module": "Parity"}))
        for i, (row, _) in enumerate(compare_proofs.proofs(reference, expected), 1):
            result = witness(i, row, translated[row["lean"]], source, target)
            file.write(port_chunks.encode(result))


def attach(result, draft):
    manifest = json.loads((result / "manifest.json").read_text())
    port_proofs.check_sources(manifest["sources"])
    if "implementation" in manifest or manifest["modules"] or manifest["theorems"] or not manifest["grammar"]:
        raise ValueError("expected the complete Rust reference result")
    if (result / "out/fail.tsv").stat().st_size or (result / "left-out.tsv").stat().st_size:
        raise ValueError("incomplete reference result")
    expected = compare_proofs.inventory(port_proofs.LEAN)
    write(result / "out/draft", draft, expected)
    print(f"Added {len(expected)} AnTT witnesses against the Rust statements", flush=True)
