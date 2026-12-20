from collections import defaultdict
from pathlib import Path

from port_chunks import references, rows


def path(src, module):
    return src / Path(*module.split(".")).with_suffix(".antt")


def render(module, declarations, children):
    imports = defaultdict(set)
    blocks = []
    for row in declarations:
        text = row["sig"]
        if row["kind"] not in ("data", "text"):
            body = row.get("term") or row.get("body")
            if not body:
                raise ValueError(f"missing body in {module}.{row['name']}")
            text += "\n" + body
        blocks.append(text)
        for name, home, *original in references(row):
            if home not in ("Prim", "ml." + module):
                imports[home].add(" as ".join([*original, name]))
    header = [f"pub mod {child}" for child in sorted(children)]
    header += [f"from {home} use {', '.join(sorted(names))}" for home, names in sorted(imports.items())]
    return "\n".join(header) + "\n\n" + "\n\n".join(blocks) + "\n"


def collect(result, src, roots, whole):
    declarations = {}
    indices = {}
    selected = defaultdict(set)
    children = defaultdict(set)
    pending = list(roots)
    pending.extend((module, None) for module in whole)
    while pending:
        module, name = pending.pop()
        if module not in declarations:
            records = list(rows(result / f"out/draft/{module}.jsonl"))
            original = path(result / "tree/src", module).read_text()
            submodules = [line[8:] for line in original.split("\n\n", 1)[0].splitlines() if line.startswith("pub mod ")]
            if render(module, records, submodules) != original:
                raise ValueError(f"checked declarations differ from draft in {module}")
            declarations[module] = records
            index = {}
            for i, row in enumerate(records):
                for key in (row["name"], *row.get("names", [])):
                    if index.setdefault(key, i) != i:
                        raise ValueError(f"ambiguous name in {module}: {key}")
            indices[module] = index
            parent = module
            while parent:
                parent, _, child = parent.rpartition(".")
                children[parent].add(child)
        if name is None:
            required = range(len(declarations[module]))
        elif name in indices[module]:
            required = [indices[module][name]]
        else:
            raise ValueError(f"missing declaration {module}.{name}")
        for i in required:
            if i in selected[module]:
                continue
            selected[module].add(i)
            for ref, home, *original in references(declarations[module][i]):
                if home.startswith(("ml.SeedbedPython.", "ml.Proofs.", "ml.Spec.")):
                    pending.append((home[3:], original[0] if original else ref))

    for module in set(selected) | (children.keys() - {""}):
        file = path(src, module)
        file.parent.mkdir(parents=True, exist_ok=True)
        kept = (declarations[module][i] for i in sorted(selected[module]))
        file.write_text(render(module, kept, children[module]))
    return sorted(children[""])
