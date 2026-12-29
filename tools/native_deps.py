import re
from collections import defaultdict
from pathlib import Path

from port_chunks import MODULE, references, rows


PART = re.escape(MODULE) + r"Part\d+"
DIRECT = re.compile(rf"^from ml\.({PART}) use (.+(?:(?<=,)\n[ \t]+.+)*)$", re.M)
NAMESPACE = re.compile(rf"^use ml\.({PART}) as ([\w-]+)$", re.M)


def parts(result):
    homes = {}
    for file in sorted((result / "out/draft").glob(f"{MODULE}Part*.jsonl")):
        if not re.fullmatch(PART, file.stem):
            continue
        for row in rows(file):
            for name in (row["name"], *row.get("names", [])):
                if name in homes:
                    raise ValueError(f"ambiguous declaration {name} in {homes[name]} and {file.stem}")
                homes[name] = file.stem
    if not homes:
        raise ValueError("missing checked function declarations")
    return homes


def resolve(text, parts):
    def home(name):
        if name not in parts:
            raise ValueError(f"missing declaration {name}")
        return parts[name]

    def direct(match):
        original, imports = match.groups()
        groups = defaultdict(list)
        for item in imports.split(","):
            item = item.strip()
            name = item.partition(" as ")[0]
            groups[home(name)].append(item)
        if list(groups) == [original]:
            return match.group()
        return "\n".join(f"from ml.{module} use {', '.join(names)}" for module, names in groups.items())

    text = DIRECT.sub(direct, text)
    aliases = {}
    for module, alias in NAMESPACE.findall(text):
        if alias in aliases:
            raise ValueError(f"ambiguous namespace {alias}")
        aliases[alias] = module
    if not aliases:
        return text

    names = "|".join(map(re.escape, aliases))
    qualified = re.compile(rf'"(?:\\.|[^"\\])*"|(?<![\w.-])({names})\.([a-zA-Z_][\w-]*)')
    needed = {alias: {} for alias in aliases}
    for alias, name in qualified.findall(text):
        if alias:
            needed[alias][home(name)] = None

    imports = {alias: {} for alias in aliases}
    available = {}
    for alias, module in aliases.items():
        if not needed[alias] or module in needed[alias]:
            imports[alias][module] = alias
            available[module] = alias
    occupied = set(re.findall(r"[\w-]+", text))
    for alias, modules in needed.items():
        for module in modules:
            if module not in available:
                name = alias
                if imports[alias]:
                    name = f"{alias}_{module.rsplit('.', 1)[1]}"
                    while name in occupied:
                        name += "_"
                    occupied.add(name)
                imports[alias][module] = name
                available[module] = name
            modules[module] = imports[alias].get(module, available[module])

    def namespace(match):
        bindings = imports[match[2]]
        return "\n".join(f"use ml.{module} as {alias}" for module, alias in bindings.items())

    def reference(match):
        alias, name = match.groups()
        if not alias:
            return match.group()
        return f"{needed[alias][home(name)]}.{name}"

    return NAMESPACE.sub(namespace, qualified.sub(reference, text))


def resolve_package(target, parts):
    for folder in ("specs", "proofs"):
        for file in (target / folder).glob("*.antt"):
            text = file.read_text()
            if "ml.SeedbedPython.FunsPart" in text:
                file.write_text(resolve(text, parts))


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
