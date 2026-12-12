from __future__ import annotations

import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "crates" / "seedbed_python" / "grammar" / "Python.asdl"
TARGET = ROOT / "crates" / "seedbed_python" / "src" / "tree.rs"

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
        if tokens[index] == "attributes":
            index = read_fields(tokens, index + 1)[1]
        return Definition(name, [], fields), index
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
    if tokens[index] == "attributes":
        index = read_fields(tokens, index + 1)[1]
    return Definition(name, constructors, None), index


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
        for definition in self.definitions:
            if definition.name in self.simple:
                continue
            name = type_name(definition.name)
            lines.append(f"    {name}({name}),")
        lines.append("}")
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

    def render(self) -> str:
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
                "use alloc::vec::Vec;",
                "",
                "use crate::error::ParseError;",
                "use crate::text::TextRange;",
            ]
        )
        parts = [header, node_id, *lists, literal, literal_struct, *enums, *nodes]
        parts += [self.node_kind(), node, self.tree()]
        return "\n\n".join(parts) + "\n"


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
    return 0


if __name__ == "__main__":
    sys.exit(main())
