#[path = "tree/fields.rs"]
mod fields;

use std::env;
use std::fs;
use std::process::ExitCode;
use std::str;

use seedbed_python::{
    CmpOperatorList, Expr, IdentifierList, LexError, Literal, LiteralKind, Node, NodeId, NodeKind,
    NodeList, OptionalNodeList, ParseError, TextRange, Tree, parse_checked, tokenize,
};

use fields::{cmp_operator_name, node_fields};

enum Value {
    Node(NodeId),
    OptionalNode(Option<NodeId>),
    Nodes(NodeList),
    OptionalNodes(OptionalNodeList),
    Identifier(TextRange),
    OptionalIdentifier(Option<TextRange>),
    Identifiers(IdentifierList),
    Constant(Literal),
    String(Literal),
    OptionalString(Option<Literal>),
    Int(u32),
    OptionalInt(Option<u32>),
    Enum(&'static str),
    Enums(CmpOperatorList),
}

struct Field {
    name: &'static str,
    value: Value,
}

fn field(name: &'static str, value: Value) -> Field {
    Field { name, value }
}

struct Dump<'a> {
    source: &'a [u8],
    tree: &'a Tree,
    lines: Vec<String>,
}

impl Dump<'_> {
    fn line(&mut self, depth: usize, label: &str, text: &str) {
        self.lines
            .push(format!("{}{label}: {text}", "  ".repeat(depth)));
    }

    fn text(&self, range: TextRange) -> String {
        let bytes = self.source.get(range.start..range.end);
        match bytes.map(str::from_utf8) {
            Some(Ok(text)) => String::from(text),
            Some(Err(_)) | None => format!("<bad range {}..{}>", range.start, range.end),
        }
    }

    fn identifier_text(&self, range: TextRange) -> String {
        self.text(range)
            .chars()
            .filter(|found| !found.is_whitespace() && *found != '\\')
            .collect()
    }

    fn node(&mut self, depth: usize, label: &str, id: NodeId) {
        let found = usize::try_from(id.0)
            .ok()
            .and_then(|index| self.tree.nodes.get(index));
        let Some(node) = found else {
            self.line(depth, label, &format!("<missing node {}>", id.0));
            return;
        };
        let (kind, fields) = node_fields(&node.kind);
        let range = node.range;
        if node.kind.has_position() {
            self.line(depth, label, &spanned(kind, range));
        } else {
            self.line(depth, label, kind);
        }
        if let Some(bad) = self.misplaced(node, &fields) {
            self.line(depth + 1, "bad identifier range", &spanned(kind, bad));
        }
        for item in fields {
            self.value(depth + 1, item.name, &item.value);
        }
    }

    fn identifier_ranges(&self, fields: &[Field]) -> Vec<TextRange> {
        let mut ranges = Vec::new();
        for item in fields {
            match item.value {
                Value::Identifier(range) => ranges.push(range),
                Value::OptionalIdentifier(range) => ranges.extend(range),
                Value::Identifiers(list) => {
                    let items = slice(&self.tree.identifiers, list.start, list.len);
                    ranges.extend_from_slice(items.unwrap_or_default());
                }
                Value::Node(_)
                | Value::OptionalNode(_)
                | Value::Nodes(_)
                | Value::OptionalNodes(_)
                | Value::Constant(_)
                | Value::String(_)
                | Value::OptionalString(_)
                | Value::Int(_)
                | Value::OptionalInt(_)
                | Value::Enum(_)
                | Value::Enums(_) => {}
            }
        }
        ranges
    }

    fn attribute_floor(&self, kind: &NodeKind) -> usize {
        let NodeKind::Expr(Expr::Attribute { value, .. }) = kind else {
            return 0;
        };
        usize::try_from(value.0)
            .ok()
            .and_then(|index| self.tree.nodes.get(index))
            .map_or(0, |found| found.range.end)
    }

    fn misplaced(&self, node: &Node, fields: &[Field]) -> Option<TextRange> {
        let floor = self.attribute_floor(&node.kind);
        let positioned = node.kind.has_position();
        let outer = node.range;
        self.identifier_ranges(fields).into_iter().find(|range| {
            let outside = positioned && (range.start < outer.start || range.end > outer.end);
            outside || range.start > range.end || range.start < floor
        })
    }

    fn list<T: Copy>(&mut self, depth: usize, label: &str, items: Option<&[T]>) -> Vec<T> {
        let Some(items) = items else {
            self.line(depth, label, "<bad list>");
            return Vec::new();
        };
        self.line(depth, label, &format!("[{}]", items.len()));
        items.to_vec()
    }

    fn nodes(&mut self, depth: usize, label: &str, list: NodeList) {
        let items = slice(&self.tree.lists, list.start, list.len);
        for (index, id) in self.list(depth, label, items).into_iter().enumerate() {
            self.node(depth + 1, &index.to_string(), id);
        }
    }

    fn optional_nodes(&mut self, depth: usize, label: &str, list: OptionalNodeList) {
        let items = slice(&self.tree.optional_lists, list.start, list.len);
        for (index, id) in self.list(depth, label, items).into_iter().enumerate() {
            self.optional_node(depth + 1, &index.to_string(), id);
        }
    }

    fn identifiers(&mut self, depth: usize, label: &str, list: IdentifierList) {
        let items = slice(&self.tree.identifiers, list.start, list.len);
        for (index, range) in self.list(depth, label, items).into_iter().enumerate() {
            let text = self.identifier_text(range);
            self.line(depth + 1, &index.to_string(), &text);
        }
    }

    fn enums(&mut self, depth: usize, label: &str, list: CmpOperatorList) {
        let items = slice(&self.tree.cmp_operators, list.start, list.len);
        for (index, op) in self.list(depth, label, items).into_iter().enumerate() {
            self.line(depth + 1, &index.to_string(), cmp_operator_name(op));
        }
    }

    fn optional_node(&mut self, depth: usize, label: &str, id: Option<NodeId>) {
        match id {
            Some(id) => self.node(depth, label, id),
            None => self.line(depth, label, "None"),
        }
    }

    fn optional_text(&mut self, depth: usize, label: &str, range: Option<TextRange>) {
        let text = match range {
            Some(range) => self.text(range),
            None => String::from("None"),
        };
        self.line(depth, label, &text);
    }

    fn optional_identifier(&mut self, depth: usize, label: &str, range: Option<TextRange>) {
        let text = match range {
            Some(range) => self.identifier_text(range),
            None => String::from("None"),
        };
        self.line(depth, label, &text);
    }

    fn value(&mut self, depth: usize, label: &str, value: &Value) {
        match *value {
            Value::Node(id) => self.node(depth, label, id),
            Value::OptionalNode(id) => self.optional_node(depth, label, id),
            Value::Nodes(list) => self.nodes(depth, label, list),
            Value::OptionalNodes(list) => self.optional_nodes(depth, label, list),
            Value::Identifier(range) => self.optional_identifier(depth, label, Some(range)),
            Value::OptionalIdentifier(range) => self.optional_identifier(depth, label, range),
            Value::Identifiers(list) => self.identifiers(depth, label, list),
            Value::Constant(literal) => {
                let kind = literal_kind_name(literal.kind);
                self.line(depth, label, &spanned(kind, literal.range));
            }
            Value::String(literal) => self.optional_text(depth, label, Some(literal.range)),
            Value::OptionalString(literal) => {
                self.optional_text(depth, label, literal.map(|item| item.range));
            }
            Value::Int(number) => {
                let text = if number == u32::MAX {
                    String::from("-1")
                } else {
                    number.to_string()
                };
                self.line(depth, label, &text);
            }
            Value::OptionalInt(number) => {
                let text = number.map_or_else(|| String::from("None"), |item| item.to_string());
                self.line(depth, label, &text);
            }
            Value::Enum(name) => self.line(depth, label, name),
            Value::Enums(list) => self.enums(depth, label, list),
        }
    }
}

fn literal_kind_name(kind: LiteralKind) -> &'static str {
    match kind {
        LiteralKind::Int => "int",
        LiteralKind::Float => "float",
        LiteralKind::Complex => "complex",
        LiteralKind::Str => "str",
        LiteralKind::Bytes => "bytes",
        LiteralKind::True => "True",
        LiteralKind::False => "False",
        LiteralKind::None => "None",
        LiteralKind::Ellipsis => "Ellipsis",
    }
}

fn spanned(name: &str, range: TextRange) -> String {
    format!("{name} {}..{}", range.start, range.end)
}

fn slice<T>(items: &[T], start: u32, len: u32) -> Option<&[T]> {
    let start = usize::try_from(start).ok()?;
    let end = start.checked_add(usize::try_from(len).ok()?)?;
    items.get(start..end)
}

fn lex_offset(error: LexError) -> usize {
    match error {
        LexError::UnexpectedByte { offset }
        | LexError::NullByte { offset }
        | LexError::UnsupportedEncoding { offset }
        | LexError::InconsistentTabs { offset }
        | LexError::TooManyIndentLevels { offset }
        | LexError::IndentTooWide { offset }
        | LexError::InconsistentDedent { offset }
        | LexError::UnmatchedBracket { offset }
        | LexError::UnclosedBracket { offset }
        | LexError::TooManyNestedBrackets { offset }
        | LexError::TooManyNestedStrings { offset }
        | LexError::TooManyNestedFields { offset } => offset,
    }
}

fn parse_error(error: ParseError) -> String {
    match error {
        ParseError::InvalidSyntax { offset } => format!("error invalid syntax {offset}"),
        ParseError::TooDeep { offset } => format!("error too deep {offset}"),
        ParseError::TooLarge => String::from("error too large"),
    }
}

fn dump(source: &[u8]) -> Result<Vec<String>, String> {
    let tokens = tokenize(source).map_err(|error| format!("error {}", lex_offset(error)))?;
    let tree = parse_checked(source, &tokens).map_err(parse_error)?;
    let mut state = Dump {
        source,
        tree: &tree,
        lines: Vec::new(),
    };
    state.node(0, "root", tree.root);
    Ok(state.lines)
}

#[expect(clippy::print_stdout, reason = "this example exists to print the tree")]
fn main() -> ExitCode {
    let Some(path) = env::args().nth(1) else {
        return ExitCode::from(2);
    };
    let Ok(source) = fs::read(&path) else {
        return ExitCode::from(2);
    };
    match dump(&source) {
        Ok(lines) => {
            for line in lines {
                println!("{line}");
            }
            ExitCode::SUCCESS
        }
        Err(message) => {
            println!("{message}");
            ExitCode::FAILURE
        }
    }
}
