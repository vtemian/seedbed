from __future__ import annotations

import json
import re
from dataclasses import dataclass


PREFIX = """
statements endOfFileToken modifiers dotDotDotToken name questionToken type initializer members escapedText
expression questionDotToken typeArguments arguments tag template argumentExpression typeName isTypeOf
typeParameters parameters body equalsGreaterThanToken asteriskToken exclamationToken equalsToken
objectAssignmentInitializer awaitModifier statement
""".split()

FLAGS = {
    "ModuleDeclaration": {"namespace_keyword": "bool", "nested_namespace": "bool",
                          "global_augmentation": "bool"},
    "VariableDeclarationList": {"0": "DeclarationKind", "2": "bool"},
}
SCALARS = {
    "attribute": ("token", "bool", ["kwWith", "kwAssert"]),
    "heritage": ("token", "bool", ["kwExtends", "kwImplements"]),
    "prefix": ("token", "TypeOperator", ["kwKeyof", "kwUnique", "kwReadonly"]),
    "typed": ("flag", "ImportPhase", []),
    "phase": ("optionalToken", "ImportPhase", ["kwType", "kwDefer"]),
}
RAW = {
    "child": {"NodeId"},
    "optional": {"NodeId", "Option<NodeId>"},
    "many": {"Items"},
    "optionalMany": {"Items", "Option<Items>"},
    "flag": {"bool"},
    "token": {"TokenKind"},
}
BIND = {
    "NodeId": "resolve",
    "Option<NodeId>": "resolveOptional",
    "Items": "resolveItems",
    "Option<Items>": "resolveOptionalItems",
}
SELECTORS = {"KeywordType", "Modifier", "Operator"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def exact(scope, expected, actual):
    want, have = set(expected), set(actual)
    require(want == have, f"{scope}: missing {sorted(want-have)}, stale {sorted(have-want)}")


def ident(value):
    require(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", value), f"Invalid identifier {value!r}")
    return value


def snake(value):
    return re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "_", value).lower()


def rust(name):
    return name[0].upper() + name[1:]


def lean(name):
    return "«constructor»" if name == "constructor" else name


@dataclass(frozen=True)
class Field:
    name: str
    ty: str
    ix: int

    @property
    def var(self):
        return f"p{self.ix}"

    @property
    def type_name(self):
        return self.ty.replace("TokenKind", "token.TokenKind").replace("bool", "Bool").replace(
            "Option<", "Option ").replace(">", "")


@dataclass(frozen=True)
class Column:
    form: str
    role: str
    code: int
    selector: str
    field: Field | None
    recipe: str | None


@dataclass
class Row:
    raw: str
    fields: list[Field]
    target: str
    columns: list[Column]
    outputs: list[str]
    choices: list[dict]

    @property
    def manual(self):
        return self.target == "!"

    @property
    def dynamic(self):
        return self.target == "@"

    @property
    def reads(self):
        return [f for f in self.fields if f.ty in BIND]

    @property
    def shape(self):
        return "." + self.raw + (" .." if self.fields else "")

    @property
    def lean_pattern(self):
        return "." + " ".join([self.raw] + [f.var for f in self.fields])

    @property
    def rust_shape(self):
        s = f"Kind::{self.raw}"
        if self.fields:
            s += "(..)" if self.fields[0].name == "0" else " { .. }"
        return s

    def pattern(self, used):
        if not used:
            return self.rust_shape
        vs = [f.var if f.name in used else "_" for f in self.fields]
        if self.fields[0].name == "0":
            return f"Kind::{self.raw}(" + ", ".join(vs) + ")"
        pairs = [f"{f.name}: {v}" for f, v in zip(self.fields, vs, strict=True)]
        return f"Kind::{self.raw} {{ " + ", ".join(pairs) + " }"


def variant_fields(source):
    text = source.read_text(encoding="utf-8")
    require(text.count("pub enum Kind {") == 1, "Expected exactly one Rust Kind declaration")
    enum, closed, _ = text.split("pub enum Kind {", 1)[1].partition("\n}")
    require(closed, "Missing Rust Kind terminator")
    enum = enum.strip()
    out = {}
    while enum:
        m = re.match(r"(\w+)\s*(?:\(([^()]*)\)|\{([^{}]*)\})?\s*,", enum)
        require(m, f"Unsupported Rust Kind syntax {enum[:90]}")
        raw, args, record = m.groups()
        require(raw not in out, f"Duplicate Rust constructor {raw}")
        fields = []
        for pos, entry in enumerate((record or args or "").strip().rstrip(",").split(",")):
            if entry.strip():
                if record is None:
                    key, ty = str(pos), entry.strip()
                else:
                    key, ty = [part.strip() for part in entry.split(":")]
                require(re.fullmatch(r"(?:Option<\w+>|\w+)", ty), f"{raw}: unsupported {entry}")
                fields.append(Field(key, ty, pos))
        out[raw] = fields
        enum = enum[m.end():].lstrip()
    return out


def column(raw, slot, arg, fields, roles, taken):
    form = slot["form"]
    role = slot["role"]
    problem = f"{raw}.{role}: {arg} cannot supply {form}"
    field = None
    if arg in {"=", "-", "false"}:
        require(form in {"=": ("derived",), "-": ("optional", "optionalMany"),
                         "false": ("flag",)}[arg], problem)
        selector = arg
    else:
        selector, _, key = arg.rpartition(":")
        require(key in fields, f"{problem} (no such source field)")
        field = fields[key]
        if selector:
            target, ty, tokens = SCALARS[selector]
            require(form == target and field.ty == ty and slot.get("choices", []) == tokens, problem)
        else:
            require(field.ty in RAW.get(form, set()), problem)
        require(key not in taken or (taken[key] == "typed" and selector == "phase"), problem)
        taken[key] = selector
    return Column(form, role, roles.index(role), selector, field, slot.get("recipe"))


def load(export, rust_source, mapping):
    data = json.loads(export.read_bytes())
    layouts = {ident(v["tag"]): v for v in data["layouts"]}
    require(len(data["tokens"]) == len(set(data["tokens"])), "Duplicate token name")
    require(len(layouts) == len(data["layouts"]), "Duplicate tag")
    roles = PREFIX.copy()
    seen = set()
    for tag, layout in layouts.items():
        require(rust(ident(layout["ctor"])) == tag, f"Noncanonical tag {tag}")
        names = [s["role"] for s in layout["slots"]]
        require(len(names) <= 32 and len(names) == len(set(names)), f"Invalid layout {tag}")
        for slot in layout["slots"]:
            role = ident(slot["role"])
            seen.add(role)
            if role not in roles:
                roles.append(role)
            if slot["form"] == "derived":
                ident(slot["recipe"])
            for token in slot.get("choices", []):
                require(token in data["tokens"], f"Invalid {tag} token {token}")
    exact("role inventory", seen, roles)
    require(len(roles) == len(set(roles)), "Repeated role ID")
    variants = variant_fields(rust_source)
    plans = {}
    for line in mapping.read_text(encoding="utf-8").splitlines():
        if line.strip():
            raw, target, *args = line.split()
            require(raw not in plans, f"Duplicate mapping for {raw}")
            plans[raw] = target, args
    exact("raw Kind inventory", variants, plans)
    exact("selector tables", SELECTORS, data["selectors"])
    rows = []
    reached = {"SourceFile", "EndOfFileToken"}
    for raw, fields in variants.items():
        target, args = plans[raw]
        names = {f.name: f for f in fields}
        columns, choices = [], []
        if target == "!":
            require(args, f"{raw} lacks a delegated inventory")
            outputs = [] if args == ["forward"] else args
        elif target == "@":
            require(raw in SELECTORS and not args and [f.ty for f in fields] == ["TokenKind"],
                    f"Invalid selector {raw}")
            choices = data["selectors"][raw]
            keys = [ident(a["token"]) for a in choices]
            require(keys and set(keys) <= set(data["tokens"]) and len(keys) == len(set(keys)),
                    f"Invalid selector token {raw}")
            outputs = [entry["tag"] for entry in choices]
            require(all(not layouts[tag]["slots"] for tag in outputs), f"Nonleaf {raw}")
        else:
            require(target in layouts, f"{raw}: unknown tag {target}")
            layout = layouts[target]["slots"]
            require(len(args) == len(layout), f"{raw}: expected {len(layout)} slots, got {len(args)}")
            used = {}
            columns = [column(raw, slot, arg, names, roles, used)
                       for slot, arg in zip(layout, args, strict=True)]
            for key, ty in FLAGS.get(raw, {}).items():
                require(key not in used and names[key].ty == ty, f"Header drift in {raw}.{key}")
                used[key] = "flags"
            exact(f"{raw} inputs", names, used)
            outputs = [target]
        reached.update(outputs)
        rows.append(Row(raw, fields, target, columns, outputs, choices))
    exact("selector rows", SELECTORS, (r.raw for r in rows if r.dynamic))
    exact("logical Kind inventory", layouts, reached)
    return layouts, roles, rows


def groups(rows):
    for start in range(0, len(rows), 8):
        yield start // 8, rows[start:start + 8]


def inventory(rows):
    lines = ["rust\tproof_family\tlogical_outputs\tindexed_roles"]
    for row in rows:
        mode = "wrapper" if row.manual else "selector" if row.dynamic else "ordinary"
        labels = ",".join(row.outputs) or "forward"
        fields = ",".join(f"{c.code}:{c.role}" for c in row.columns)
        lines.append("\t".join((row.raw, mode, labels, fields)))
    return "\n".join(lines) + "\n"
