import json

MODULE = "SeedbedPython.Funs"
HOME = "ml." + MODULE


def encode(row):
    return (json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n").encode()


def rows(path):
    with path.open("rb") as source:
        if json.loads(next(source)) != {"module": path.stem}:
            raise ValueError(f"{path}: unexpected module")
        for line in source:
            yield json.loads(line)


def references(row):
    yield from row["uses"]
    yield from row["term_uses"]


def plan(core, limit):
    homes = {}
    groups = {}
    size = 0
    for row in rows(core):
        body = row.get("term") or row.get("body")
        if row["kind"] not in {"thm", "def"} or not body:
            raise ValueError(f"incomplete declaration: {row['name']}")
        if "pub" not in row["sig"].split(None, 2)[:2]:
            raise ValueError(f"private declaration: {row['name']}")
        length = len(row["sig"].encode()) + 1 + len(body.encode())
        if not groups or size + length > limit:
            module = f"{MODULE}Part{len(groups) + 1:03d}"
            groups[module] = 0
            size = 0
        size += length
        groups[module] += 1
        for name in (row["name"], *row.get("names", [])):
            if name in homes:
                raise ValueError(f"duplicate declaration: {name}")
            homes[name] = "ml." + module
        for ref in references(row):
            if ref[1] == HOME and ref[0] not in homes:
                raise ValueError(f"forward or missing reference: {ref}")
    if not groups:
        raise ValueError(f"empty module: {core}")
    return homes, groups


def relocate(row, homes):
    for ref in references(row):
        if ref[1] == HOME:
            if len(ref) != 2 or ref[0] not in homes:
                raise ValueError(f"unknown or aliased reference: {ref}")
            ref[1] = homes[ref[0]]
        elif ref[0] in homes:
            raise ValueError(f"wrong module: {ref}")
    return encode(row)


def split(draft, limit=5_000_000):
    core = draft / f"{MODULE}.jsonl"
    if not core.exists() or core.stat().st_size <= limit:
        return
    homes, groups = plan(core, limit)
    if len(groups) == 1:
        return
    out = draft.with_name("partitioned")
    out.mkdir()
    declarations = rows(core)
    for module, count in groups.items():
        with (out / f"{module}.jsonl").open("xb") as target:
            target.write(encode({"module": module}))
            for _ in range(count):
                row = next(declarations)
                if homes[row["name"]] != "ml." + module:
                    raise ValueError(f"wrong partition for {row['name']}")
                target.write(relocate(row, homes))
    if next(declarations, None) is not None:
        raise ValueError("unassigned declarations")
    marker = HOME.encode()
    for path in sorted(draft.glob("*.jsonl")):
        if path == core:
            continue
        with path.open("rb") as source, (out / path.name).open("xb") as target:
            target.write(next(source))
            for line in source:
                target.write(relocate(json.loads(line), homes) if marker in line else line)
    draft.rename(draft.with_name("unsplit"))
    out.rename(draft)


def theorem_names(draft, prefixes=("Proofs", "Spec")):
    for path in draft.glob("*.jsonl"):
        if prefixes is None or path.stem.split(".")[0] in prefixes:
            for row in rows(path):
                if row["kind"] == "thm" and row.get("term"):
                    yield row["lean"]
