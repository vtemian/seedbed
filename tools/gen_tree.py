from __future__ import annotations

import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "crates" / "seedbed_python" / "grammar" / "Python.asdl"
TARGET = ROOT / "crates" / "seedbed_python" / "src" / "tree.rs"
FIELDS = ROOT / "crates" / "seedbed_python" / "examples" / "tree" / "fields.rs"
CHILDREN = ROOT / "crates" / "seedbed_python_ast" / "src" / "children.rs"
NODE_TYPES = ROOT / "crates" / "seedbed_python_ast" / "src" / "node_type.rs"

TYPE_NAMES = {
    "mod": "Mod",
    "stmt": "Stmt",
    "expr": "Expr",
    "expr_context": "ExprContext",
    "boolop": "BoolOperator",
    "operator": "Operator",
    "unaryop": "UnaryOperator",
    "cmpop": "CmpOperator",
    "comprehension": "Comprehension",
    "excepthandler": "ExceptHandler",
    "arguments": "Arguments",
    "arg": "Arg",
    "keyword": "Keyword",
    "alias": "Alias",
    "withitem": "WithItem",
    "match_case": "MatchCase",
    "pattern": "Pattern",
    "type_ignore": "TypeIgnore",
    "type_param": "TypeParam",
}

BUILTINS = {
    "identifier": "TextRange",
    "string": "Literal",
    "constant": "Literal",
    "int": "u32",
}

LITERAL_KINDS = ["Int", "Float", "Complex", "Str", "Bytes", "True", "False", "None", "Ellipsis"]

KEYWORDS = {"type", "match", "async", "await", "loop", "move", "ref", "self", "impl", "use"}

VALUES = {
    ("node", ""): "Node",
    ("node", "?"): "OptionalNode",
    ("node", "*"): "Nodes",
    ("node", "?*"): "OptionalNodes",
    ("identifier", ""): "Identifier",
    ("identifier", "?"): "OptionalIdentifier",
    ("identifier", "*"): "Identifiers",
    ("constant", ""): "Constant",
    ("string", ""): "String",
    ("string", "?"): "OptionalString",
    ("int", ""): "Int",
    ("int", "?"): "OptionalInt",
    ("enum", ""): "Enum",
    ("enum", "*"): "Enums",
}

CHILD_METHODS = {"": "one", "?": "optional", "*": "list", "?*": "optional_list"}

COLLECTOR = """
#[derive(Clone, Copy)]
pub(crate) struct Child {
    pub(crate) field: Field,
    pub(crate) id: NodeId,
}

pub(crate) struct Children<'tree> {
    tree: &'tree Tree,
    found: Vec<Child>,
}

impl<'tree> Children<'tree> {
    pub(crate) fn new(tree: &'tree Tree) -> Self {
        Self { tree, found: Vec::new() }
    }

    pub(crate) fn of(&mut self, kind: &NodeKind) -> &[Child] {
        self.found.clear();
        self.node(kind);
        &self.found
    }

    fn one(&mut self, field: Field, id: NodeId) {
        self.found.push(Child { field, id });
    }

    fn optional(&mut self, field: Field, id: Option<NodeId>) {
        self.found.extend(id.map(|id| Child { field, id }));
    }

    fn list(&mut self, field: Field, list: NodeList) {
        let ids = &self.tree.lists[span(list.start, list.len)];
        self.found.extend(ids.iter().map(|id| Child { field, id: *id }));
    }

    fn optional_list(&mut self, field: Field, list: OptionalNodeList) {
        let ids = &self.tree.optional_lists[span(list.start, list.len)];
        self.found.extend(ids.iter().flatten().map(|id| Child { field, id: *id }));
    }
""".strip()

SPAN = """
fn span(start: u32, len: u32) -> Range<usize> {
    let start = position(start);
    start..start + position(len)
}
""".strip()

LONG_FUNCTION = 100


@dataclass
class Field:
    kind: str
    quantifier: str
    name: str


@dataclass
class Constructor:
    name: str
    fields: list[Field]


@dataclass
class Definition:
    name: str
    constructors: list[Constructor]
    product: list[Field] | None
    positioned: bool


@dataclass
class ListKind:
    struct: str
    item: str
    vector: str
    push: str


def words(text: str) -> list[str]:
    text = re.sub(r"--[^\n]*", "", text)
    return re.findall(r"[A-Za-z_][A-Za-z_0-9]*|\?\*|[=|(),?*{}]", text)


def read_fields(tokens: list[str], index: int) -> tuple[list[Field], int]:
    fields: list[Field] = []
    index += 1
    while tokens[index] != ")":
        kind = tokens[index]
        index += 1
        quantifier = ""
        if tokens[index] in {"?", "*", "?*"}:
            quantifier = tokens[index]
            index += 1
        fields.append(Field(kind, quantifier, tokens[index]))
        index += 1
        if tokens[index] == ",":
            index += 1
    return fields, index + 1


def read_definition(tokens: list[str], index: int) -> tuple[Definition, int]:
    name = tokens[index]
    index += 2
    if tokens[index] == "(":
        fields, index = read_fields(tokens, index)
        positioned = tokens[index] == "attributes"
        if positioned:
            index = read_fields(tokens, index + 1)[1]
        return Definition(name, [], fields, positioned), index
    constructors: list[Constructor] = []
    while True:
        constructor = tokens[index]
        index += 1
        fields: list[Field] = []
        if tokens[index] == "(":
            fields, index = read_fields(tokens, index)
        constructors.append(Constructor(constructor, fields))
        if tokens[index] != "|":
            break
        index += 1
    positioned = tokens[index] == "attributes"
    if positioned:
        index = read_fields(tokens, index + 1)[1]
    return Definition(name, constructors, None, positioned), index


def read_module(text: str) -> list[Definition]:
    tokens = words(text)
    index = tokens.index("{") + 1
    definitions: list[Definition] = []
    while tokens[index] != "}":
        definition, index = read_definition(tokens, index)
        definitions.append(definition)
    return definitions


def is_simple(definition: Definition) -> bool:
    return definition.product is None and all(not item.fields for item in definition.constructors)


def type_name(kind: str) -> str:
    if kind not in TYPE_NAMES:
        raise SystemExit(f"tools/gen_tree.py has no Rust name for ASDL type {kind}")
    return TYPE_NAMES[kind]


def snake(name: str) -> str:
    return re.sub(r"(?<!^)(?=[A-Z])", "_", name).lower()


class Renderer:
    def __init__(self, definitions: list[Definition]) -> None:
        self.definitions = definitions
        self.simple = {item.name for item in definitions if is_simple(item)}
        self.lists: dict[str, ListKind] = {}

    def item_type(self, kind: str) -> str:
        if kind in BUILTINS:
            return BUILTINS[kind]
        if kind in self.simple:
            return type_name(kind)
        type_name(kind)
        return "NodeId"

    def list_kind(self, item: str) -> ListKind:
        if item not in self.lists:
            names = {
                "NodeId": ("NodeList", "lists", "push_list"),
                "Option<NodeId>": ("OptionalNodeList", "optional_lists", "push_optional_list"),
                "TextRange": ("IdentifierList", "identifiers", "push_identifiers"),
            }
            if item in names:
                struct, vector, push = names[item]
            else:
                struct = f"{item}List"
                vector = f"{snake(item)}s"
                push = f"push_{vector}"
            self.lists[item] = ListKind(struct, item, vector, push)
        return self.lists[item]

    def field_type(self, field: Field) -> str:
        item = self.item_type(field.kind)
        if field.quantifier == "?":
            return f"Option<{item}>"
        if field.quantifier == "*":
            return self.list_kind(item).struct
        if field.quantifier == "?*":
            return self.list_kind(f"Option<{item}>").struct
        return item

    def field_line(self, field: Field, visibility: str) -> str:
        name = f"{field.name}_" if field.name in KEYWORDS else field.name
        return f"{visibility}{name}: {self.field_type(field)},"

    def simple_enum(self, definition: Definition) -> str:
        variants = [f"    {item.name}," for item in definition.constructors]
        header = f"#[derive(Clone, Copy)]\npub enum {type_name(definition.name)} {{"
        return "\n".join([header, *variants, "}"])

    def sum_enum(self, definition: Definition) -> str:
        lines = [f"pub enum {type_name(definition.name)} {{"]
        for item in definition.constructors:
            if not item.fields:
                lines.append(f"    {item.name},")
                continue
            lines.append(f"    {item.name} {{")
            lines += [f"        {self.field_line(field, '')}" for field in item.fields]
            lines.append("    },")
        lines.append("}")
        return "\n".join(lines)

    def product(self, definition: Definition) -> str:
        fields = definition.product or []
        lines = [f"pub struct {type_name(definition.name)} {{"]
        lines += [f"    {self.field_line(field, 'pub ')}" for field in fields]
        lines.append("}")
        return "\n".join(lines)

    def node_kind(self) -> str:
        lines = ["pub enum NodeKind {"]
        arms: list[str] = []
        for definition in self.definitions:
            if definition.name in self.simple:
                continue
            name = type_name(definition.name)
            lines.append(f"    {name}({name}),")
            arms.append(f"            NodeKind::{name}(_) => {str(definition.positioned).lower()},")
        lines += ["}", "", "impl NodeKind {", "    #[must_use]"]
        lines += ["    pub fn has_position(&self) -> bool {", "        match self {", *arms]
        lines += ["        }", "    }", "}"]
        return "\n".join(lines)

    def list_struct(self, kind: ListKind) -> str:
        return "\n".join(
            [
                "#[derive(Clone, Copy)]",
                f"pub struct {kind.struct} {{",
                "    pub start: u32,",
                "    pub len: u32,",
                "}",
            ]
        )

    def push_function(self, kind: ListKind) -> str:
        return "\n".join(
            [
                f"    pub fn {kind.push}(&mut self, items: &[{kind.item}]) -> Result<{kind.struct}, ParseError> {{",
                f"        let Ok(start) = u32::try_from(self.{kind.vector}.len()) else {{",
                "            return Err(ParseError::TooLarge);",
                "        };",
                "        let mut index = 0;",
                "        while index < items.len() {",
                f"            let Ok(_) = u32::try_from(self.{kind.vector}.len()) else {{",
                "                return Err(ParseError::TooLarge);",
                "            };",
                f"            self.{kind.vector}.push(items[index]);",
                "            index += 1;",
                "        }",
                f"        let Ok(end) = u32::try_from(self.{kind.vector}.len()) else {{",
                "            return Err(ParseError::TooLarge);",
                "        };",
                f"        Ok({kind.struct} {{",
                "            start,",
                "            len: end - start,",
                "        })",
                "    }",
            ]
        )

    def tree(self) -> str:
        kinds = list(self.lists.values())
        lines = ["pub struct Tree {", "    pub nodes: Vec<Node>,"]
        lines += [f"    pub {kind.vector}: Vec<{kind.item}>," for kind in kinds]
        lines += ["    pub root: NodeId,", "}", "", "impl Tree {"]
        lines += [
            "    pub fn push(&mut self, node: Node) -> Result<NodeId, ParseError> {",
            "        let Ok(index) = u32::try_from(self.nodes.len()) else {",
            "            return Err(ParseError::TooLarge);",
            "        };",
            "        self.nodes.push(node);",
            "        Ok(NodeId(index))",
            "    }",
        ]
        for kind in kinds:
            lines += ["", self.push_function(kind)]
        lines.append("}")
        return "\n".join(lines)

    def render(self, prelude: str = "use alloc::vec::Vec;") -> str:
        enums = [self.simple_enum(item) for item in self.definitions if item.name in self.simple]
        nodes = [
            self.product(item) if item.product is not None else self.sum_enum(item)
            for item in self.definitions
            if item.name not in self.simple
        ]
        literal = "\n".join(
            ["#[derive(Clone, Copy)]", "pub enum LiteralKind {"]
            + [f"    {kind}," for kind in LITERAL_KINDS]
            + ["}"]
        )
        literal_struct = "\n".join(
            [
                "#[derive(Clone, Copy)]",
                "pub struct Literal {",
                "    pub range: TextRange,",
                "    pub kind: LiteralKind,",
                "}",
            ]
        )
        node = "\n".join(
            ["pub struct Node {", "    pub kind: NodeKind,", "    pub range: TextRange,", "}"]
        )
        node_id = "#[derive(Clone, Copy)]\npub struct NodeId(pub u32);"
        lists = [self.list_struct(kind) for kind in self.lists.values()]
        header = "\n".join(
            [
                prelude,
                "",
                "use crate::error::ParseError;",
                "use crate::text::TextRange;",
            ]
        )
        parts = [header, node_id, *lists, literal, literal_struct, *enums, *nodes]
        parts += [self.node_kind(), node, self.tree()]
        return "\n\n".join(parts) + "\n"


def field_name(field: Field) -> str:
    return f"{field.name}_" if field.name in KEYWORDS else field.name


class FieldsRenderer:
    def __init__(self, definitions: list[Definition]) -> None:
        self.definitions = definitions
        self.simple = {item.name for item in definitions if is_simple(item)}

    def category(self, field: Field) -> str:
        if field.kind in BUILTINS:
            return field.kind
        if field.kind in self.simple:
            return "enum"
        type_name(field.kind)
        return "node"

    def value(self, field: Field, access: str) -> str:
        category = self.category(field)
        key = (category, field.quantifier)
        if key not in VALUES:
            raise SystemExit(f"tools/gen_tree.py cannot dump {field.kind}{field.quantifier}")
        if key == ("enum", ""):
            return f"Value::Enum({snake(type_name(field.kind))}_name({access}))"
        if key == ("enum", "*") and field.kind != "cmpop":
            raise SystemExit(f"tools/gen_tree.py cannot dump {field.kind}*")
        return f"Value::{VALUES[key]}({access})"

    def entries(self, fields: list[Field], prefix: str) -> str:
        items = [
            f'field("{item.name}", {self.value(item, prefix + field_name(item))})' for item in fields
        ]
        return f"vec![{', '.join(items)}]" if items else "Vec::new()"

    def name_function(self, definition: Definition) -> str:
        name = type_name(definition.name)
        lines = [f"pub(crate) fn {snake(name)}_name(value: {name}) -> &'static str {{", "    match value {"]
        lines += [f'        {name}::{item.name} => "{item.name}",' for item in definition.constructors]
        lines += ["    }", "}"]
        return "\n".join(lines)

    def sum_function(self, definition: Definition) -> str:
        name = type_name(definition.name)
        lines = [
            f"fn {snake(name)}_fields(kind: &{name}) -> (&'static str, Vec<Field>) {{",
            "    match kind {",
        ]
        for item in definition.constructors:
            pattern = f"{name}::{item.name}"
            if item.fields:
                pattern += " { " + ", ".join(field_name(field) for field in item.fields) + " }"
            lines.append(f'        {pattern} => ("{item.name}", {self.entries(item.fields, "*")}),')
        lines += ["    }", "}"]
        return "\n".join(lines)

    def node_function(self) -> str:
        lines = [
            "pub(crate) fn node_fields(kind: &NodeKind) -> (&'static str, Vec<Field>) {",
            "    match kind {",
        ]
        for definition in self.definitions:
            if definition.name in self.simple:
                continue
            name = type_name(definition.name)
            if definition.product is None:
                lines.append(f"        NodeKind::{name}(group) => {snake(name)}_fields(group),")
                continue
            entries = self.entries(definition.product, "node.")
            lines.append(f'        NodeKind::{name}(node) => ("{definition.name}", {entries}),')
        lines += ["    }", "}"]
        return "\n".join(lines)

    def render(self, long: set[str]) -> str:
        imported = sorted(
            type_name(item.name) for item in self.definitions if item.product is None
        )
        header = "\n".join(
            [
                f"use seedbed_python::{{{', '.join([*imported, 'NodeKind'])}}};",
                "",
                "use crate::{Field, Value, field};",
            ]
        )
        parts = [header]
        parts += [self.name_function(item) for item in self.definitions if item.name in self.simple]
        parts += [
            self.sum_function(item)
            for item in self.definitions
            if item.name not in self.simple and item.product is None
        ]
        parts.append(self.node_function())
        marked = [mark_long(part, long) for part in parts]
        return "\n\n".join(marked) + "\n"


def camel(name: str) -> str:
    return "".join(word.capitalize() for word in name.split("_"))


class ChildrenRenderer:
    def __init__(self, definitions: list[Definition]) -> None:
        simple = {item.name for item in definitions if is_simple(item)}
        self.definitions = [item for item in definitions if item.name not in simple]
        self.leaves = simple | set(BUILTINS)

    def nodes(self, fields: list[Field]) -> list[Field]:
        return [field for field in fields if field.kind not in self.leaves]

    def field_names(self) -> list[str]:
        groups = [
            fields
            for item in self.definitions
            for fields in [item.product or [], *(entry.fields for entry in item.constructors)]
        ]
        return list(dict.fromkeys(field.name for fields in groups for field in self.nodes(fields)))

    def field_enum(self) -> str:
        names = self.field_names()
        lines = ["#[derive(Clone, Copy, Debug, PartialEq, Eq)]", "pub enum Field {"]
        lines += [f"    {camel(name)}," for name in names]
        lines += ["}", "", "impl Field {", "    #[must_use]"]
        lines += ["    pub fn name(self) -> &'static str {", "        match self {"]
        lines += [f'            Field::{camel(name)} => "{name}",' for name in names]
        lines += ["        }", "    }", "}"]
        return "\n".join(lines)

    def calls(self, fields: list[Field], prefix: str) -> list[str]:
        return [
            f"self.{CHILD_METHODS[field.quantifier]}(Field::{camel(field.name)}, {prefix}{field_name(field)});"
            for field in self.nodes(fields)
        ]

    def arm(self, name: str, item: Constructor) -> str:
        bound = [field_name(field) for field in self.nodes(item.fields)]
        if len(bound) < len(item.fields):
            bound.append("..")
        pattern = f"{name}::{item.name}" + (f" {{ {', '.join(bound)} }}" if item.fields else "")
        return f"{pattern} => {{ {' '.join(self.calls(item.fields, '*'))} }}"

    def method(self, definition: Definition) -> str:
        name = type_name(definition.name)
        if definition.product is not None:
            body = self.calls(definition.product, "node.")
            return "\n".join([f"fn {snake(name)}_children(&mut self, node: &{name}) {{", *body, "}"])
        arms = [self.arm(name, item) for item in definition.constructors]
        return "\n".join([f"fn {snake(name)}_children(&mut self, node: &{name}) {{", "match node {", *arms, "}", "}"])

    def has_children(self, definition: Definition) -> bool:
        groups = [definition.product or [], *(item.fields for item in definition.constructors)]
        return any(self.nodes(fields) for fields in groups)

    def node_method(self) -> str:
        lines = ["fn node(&mut self, kind: &NodeKind) {", "match kind {"]
        for definition in self.definitions:
            name = type_name(definition.name)
            if self.has_children(definition):
                lines.append(f"NodeKind::{name}(node) => self.{snake(name)}_children(node),")
            else:
                lines.append(f"NodeKind::{name}(_) => {{}}")
        return "\n".join([*lines, "}", "}"])

    def render(self, long: set[str]) -> str:
        walked = [item for item in self.definitions if self.has_children(item)]
        names = [type_name(item.name) for item in walked]
        imported = sorted([*names, "NodeId", "NodeKind", "NodeList", "OptionalNodeList", "Tree"])
        header = "\n".join(
            [
                "use std::ops::Range;",
                "",
                f"use seedbed_python::{{{', '.join(imported)}}};",
                "",
                "use crate::index::position;",
            ]
        )
        methods = [self.node_method(), *(mark_long(self.method(item), long) for item in walked)]
        collector = "\n\n".join([COLLECTOR, *methods]) + "\n}"
        return "\n\n".join([header, self.field_enum(), collector, SPAN]) + "\n"


class NodeTypeRenderer:
    def __init__(self, definitions: list[Definition]) -> None:
        self.definitions = [item for item in definitions if not is_simple(item)]

    def names(self) -> list[str]:
        names = [
            name
            for item in self.definitions
            for name in ([type_name(item.name)] if item.product is not None else [entry.name for entry in item.constructors])
        ]
        if len(set(names)) < len(names):
            raise SystemExit("tools/gen_tree.py found two node kinds with one name")
        return names

    def of_sum(self, definition: Definition) -> str:
        name = type_name(definition.name)
        lines = [f"fn of_{snake(name)}(node: &{name}) -> NodeType {{", "match node {"]
        for item in definition.constructors:
            pattern = f"{name}::{item.name}" + (" { .. }" if item.fields else "")
            lines.append(f"{pattern} => NodeType::{item.name},")
        return "\n".join([*lines, "}", "}"])

    def of_node(self) -> str:
        lines = ["#[must_use]", "pub fn of(kind: &NodeKind) -> Self {", "match kind {"]
        for definition in self.definitions:
            name = type_name(definition.name)
            if definition.product is None:
                lines.append(f"NodeKind::{name}(node) => of_{snake(name)}(node),")
            else:
                lines.append(f"NodeKind::{name}(_) => Self::{name},")
        return "\n".join([*lines, "}", "}"])

    def slot(self) -> str:
        lines = ["pub(crate) fn slot(self) -> usize {", "match self {"]
        lines += [f"Self::{name} => {at}," for at, name in enumerate(self.names())]
        return "\n".join([*lines, "}", "}"])

    def render(self) -> str:
        names = self.names()
        sums = [item for item in self.definitions if item.product is None]
        imported = sorted([*(type_name(item.name) for item in sums), "NodeKind"])
        variants = "\n".join(f"{name}," for name in names)
        listed = "\n".join(f"Self::{name}," for name in names)
        methods = "\n\n".join(
            [f"pub const ALL: [Self; {len(names)}] = [\n{listed}\n];", self.of_node(), self.slot()]
        )
        parts = [
            f"use seedbed_python::{{{', '.join(imported)}}};",
            f"#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub enum NodeType {{\n{variants}\n}}",
            f"impl NodeType {{\n{methods}\n}}",
            *(self.of_sum(item) for item in sums),
        ]
        return "\n\n".join(parts) + "\n"


def mark_long(part: str, long: set[str]) -> str:
    match = re.search(r"fn (\w+)\(", part)
    if match is None or match.group(1) not in long:
        return part
    reason = '#[expect(clippy::too_many_lines, reason = "one arm per ASDL constructor")]'
    return f"{reason}\n{part}"


def long_functions(text: str) -> set[str]:
    found: set[str] = set()
    lines = text.splitlines()
    for index, line in enumerate(lines):
        match = re.match(r"( *)(?:pub\(crate\) )?fn (\w+)\(", line)
        if match is None:
            continue
        end = next(row for row in range(index, len(lines)) if lines[row] == f"{match.group(1)}}}")
        if end - index + 1 > LONG_FUNCTION:
            found.add(match.group(2))
    return found


def render_marked(renderer: FieldsRenderer | ChildrenRenderer) -> str:
    first = format_rust(renderer.render(set()))
    return format_rust(renderer.render(long_functions(first)))


def format_rust(text: str) -> str:
    done = subprocess.run(
        ["rustfmt", "--edition", "2024", "--emit", "stdout"],
        input=text,
        capture_output=True,
        text=True,
        cwd=ROOT,
        check=False,
    )
    if done.returncode != 0:
        raise SystemExit(done.stderr)
    return done.stdout


def main() -> int:
    definitions = read_module(SOURCE.read_text())
    TARGET.write_text(format_rust(Renderer(definitions).render()))
    FIELDS.parent.mkdir(parents=True, exist_ok=True)
    FIELDS.write_text(render_marked(FieldsRenderer(definitions)))
    CHILDREN.write_text(render_marked(ChildrenRenderer(definitions)))
    NODE_TYPES.write_text(format_rust(NodeTypeRenderer(definitions).render()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
