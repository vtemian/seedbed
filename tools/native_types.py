import argparse
import re
from pathlib import Path

from port_chunks import rows

PRELUDE = """from ml.Aeneas.Std.Alloc.Vec.Root use Vec-val
from ml.Aeneas.Std.Array.Array use Array-val
from ml.Aeneas.Std.Scalar.Core use UScalar, UScalar-val, UScalar-coded,
    UScalarTy-U8-con, UScalarTy-U32-con, UScalarTy-Usize-con
from ml.Base.Data use Bool-coded
from ml.Init.Prelude use List as LeanList, List-nil-con, List-cons-con,
    Option as LeanOption, Option-none-con, Option-some-con, Option-coded
use ml.SeedbedPython.Types as model
use Rattle.seedbed_python.types as rt
from std.List use List, [], ◌∷◌
from std.Option use Option, some, none

abbrev pub many : {A B : Type 0} → (A → B) → LeanList A → List B
many f List-nil-con = []
many f (List-cons-con x xs) = f x ∷ many f xs

abbrev pub optional : {A B : Type 0} → (A → B) → LeanOption A → Option B
optional f Option-none-con = none
optional f (Option-some-con x) = some (f x)

abbrev pub tree-NodeId : UScalar UScalarTy-U32-con → rt.tree-NodeId
tree-NodeId x = record { field-0 = UScalar-val {ty = UScalarTy-U32-con} x }
"""


def source_types(lean):
    if re.findall(r"^def .+$", lean, re.M) != ["def tree.NodeId := Std.U32"]:
        raise ValueError("expected the U32 node ID alias")
    items = re.findall(r"^(structure|inductive) ([\w.]+)(.*?)\n\n", lean + "\n\n", re.M | re.S)
    for kind, name, body in items:
        header, _, entries = body.partition("\n")
        if header != (" (T : Type _) where" if name == "parser.Hit" else " where"):
            raise ValueError(f"unsupported header for {name}: {header}")
        record = kind == "structure"
        parts = re.split(r"^  (?=«?\w+»? :)" if record else r"^\| ", entries, flags=re.M)
        if parts[0] or len(parts) < 2:
            raise ValueError(f"missing fields or variants of {name}")
        fields = []
        for part in parts[1:]:
            label, _, signature = part.partition(" :")
            types = [" ".join(t.split()) for t in signature.split("→")]
            if not record and types.pop() != name:
                raise ValueError(f"unexpected variant type in {name}")
            fields.append((label.strip("«»"), types))
        yield name, record, fields


def scalar(ty):
    if ty == "tree.NodeId":
        ty = "Std.U32"
    if ty not in ("Std.U32", "Std.U8", "Std.Usize"):
        raise ValueError(f"unexpected scalar {ty}")
    return "{ty = UScalarTy-" + ty[4:] + "-con}"


def coded(ty, models):
    if ty.startswith("Option "):
        return "(Option-coded ⦃cα = " + coded(ty[7:], models) + "⦄)"
    if ty == "Bool":
        return "Bool-coded"
    if ty in models:
        return "model." + models[ty] + "-coded"
    return "(UScalar-coded " + scalar(ty) + ")"


def project(ty, value, models):
    if ty.startswith("((") and ty.endswith("))"):
        left, right = ty[2:-2].split(") × (")
        return f"({project(left, value + '.0', models)}, {project(right, value + '.1', models)})"
    if ty in ("T", "Bool"):
        return f"f {value}" if ty == "T" else value
    if ty.startswith("Std."):
        return f"UScalar-val {scalar(ty)} {value}"
    if ty.startswith("Option "):
        return f"optional (λ item. {project(ty[7:], 'item', models)}) {value}"
    if ty.startswith(("alloc.vec.Vec ", "Array ")):
        kind, elem = ty.split(" ", 1)
        if kind == "Array":
            elem, size = elem.rsplit(" ", 1)
            if not re.fullmatch(r"\d+#usize", size):
                raise ValueError(f"unexpected array length {size}")
        elem = elem.removeprefix("(").removesuffix(")")
        val = "Array-val" if kind == "Array" else "Vec-val"
        items = f"({val} ⦃cα = {coded(elem, models)}⦄ {value})"
        return f"many (λ el. {project(elem, 'el', models)}) {items}"
    if ty not in models and ty != "tree.NodeId":
        raise ValueError(f"missing projection for {ty}")
    return f"{ty.replace('.', '-')} {value}"


def variant(name, label, args, types, models):
    values = " ".join(f"({project(t, arg, models)})" for t, arg in zip(types, args, strict=True))
    return f"rt.{name}.{label} {values}".rstrip()


def spelling(label):
    return label.replace("_", "").lower()


def declaration(key, record, fields, row, models):
    name = key.replace(".", "-")
    model = "model." + row["name"]
    header = f"abbrev pub {name} : {model} → rt.{name}"
    lhs = name
    if key == "parser.Hit":
        header = f"abbrev pub {name} : {{A B : Type 0}} → (A → B) → {model} A → rt.{name} B"
        lhs += " f"
    yield header
    if row["sig"].startswith("pub record "):
        attrs = re.findall(r"^  pub (\S+) :", row["sig"], re.M)
        if not record and len(fields) == 1:
            label, types = fields[0]
            args = ["x." + field for field in attrs]
            yield f"{lhs} x = " + variant(name, label, args, types, models)
            return
        if not record or [a.rstrip("'") for a in attrs] != [label for label, _ in fields]:
            raise ValueError(f"field mismatch in {key}")
        values = []
        for (field, (ty,)), attr in zip(fields, attrs, strict=True):
            native = field if field == attr else f"«{field}»"
            values.append(f"{native} = {project(ty, 'x.' + attr, models)}")
        yield f"{lhs} x = record {{ " + ";\n    ".join(values) + " }"
        return
    if record or not row["sig"].startswith("pub data "):
        raise ValueError(f"expected a data type for {key}")
    cons = re.findall(r"^  (\S+) :", row["sig"], re.M)
    for (label, types), ctor in zip(fields, cons, strict=True):
        if not ctor.endswith("-con") or spelling(ctor.split("-")[-2]) != spelling(label):
            raise ValueError(f"constructor mismatch for {key}.{label}")
        args = [f"a{i}" for i in range(len(types))]
        pattern = "model." + ctor
        if args:
            pattern = f"({pattern} {' '.join(args)})"
        yield f"{lhs} {pattern} = " + variant(name, label, args, types, models)


def projections(lean, records):
    data = {}
    for row in records:
        if row["kind"] == "data":
            if not row["lean"].startswith("seedbed_python."):
                raise ValueError(f"unexpected type namespace: {row['lean']}")
            name = row["lean"].removeprefix("seedbed_python.")
            if name in data:
                raise ValueError(f"duplicate data type {name}")
            data[name] = row
    blocks = [PRELUDE.rstrip()]
    models = {}
    for key, record, fields in source_types(lean):
        if key not in data:
            raise ValueError(f"missing translated type {key}")
        row = data.pop(key)
        blocks.append("\n".join(declaration(key, record, fields, row, models)))
        models[key] = row["name"]
    if data or not models:
        raise ValueError(f"incomplete type coverage: {sorted(data)}")
    return "\n\n".join(blocks) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Map extracted Rattle values to their native proof types")
    parser.add_argument("types", type=Path)
    parser.add_argument("draft", type=Path)
    args = parser.parse_args()
    print(projections(args.types.read_text(), rows(args.draft)), end="")
