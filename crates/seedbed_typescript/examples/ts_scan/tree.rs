use std::fmt::Write;
use std::io;

use seedbed_typescript::{
    Arena, Delimited, Goal, Items, Mode, Node, NodeId, NodeKind, Parsed, Parser, Span, Trace,
    parse_annotation, parse_parameter_list, parse_type, parse_type_arguments, parse_type_parameter,
    parse_type_parameters,
};

fn spelling(src: &[u8], span: Span) -> io::Result<String> {
    let bytes = src
        .get(span.start..span.stop)
        .ok_or(io::ErrorKind::InvalidData)?;
    let mut quoted = String::from("\"");
    for unit in str::from_utf8(bytes)
        .map_err(io::Error::other)?
        .encode_utf16()
    {
        write!(quoted, r"\u{unit:04x}").map_err(io::Error::other)?;
    }
    quoted.push('"');
    Ok(quoted)
}

fn name_json(src: &[u8], arena: &Arena, id: NodeId) -> io::Result<String> {
    let child = arena.node(id).ok_or(io::ErrorKind::InvalidData)?;
    if !matches!(child.kind, NodeKind::Identifier) {
        return Err(io::Error::other("expected an identifier"));
    }
    node_json(src, arena, child)
}

fn child_json(src: &[u8], arena: &Arena, id: NodeId) -> io::Result<String> {
    let child = arena.node(id).ok_or(io::ErrorKind::InvalidData)?;
    node_json(src, arena, child)
}

fn node_json(src: &[u8], arena: &Arena, node: &Node) -> io::Result<String> {
    let Span { start, stop } = node.span;
    if start > stop || stop > src.len() {
        return Err(io::Error::other("invalid node span"));
    }
    let (kind, fields) = match &node.kind {
        NodeKind::Identifier => {
            let text = spelling(src, node.span)?;
            ("Identifier", format!(r#"["spelling",{text}]"#))
        }
        NodeKind::NumberKeyword => ("NumberKeyword", String::new()),
        NodeKind::TypeReference { name, arguments } => {
            let name = name_json(src, arena, *name)?;
            let args = match arguments {
                Some(items) => items_json(src, arena, items)?,
                None => String::from("null"),
            };
            let fields = format!(r#"["typeName",{name}],["typeArguments",{args}]"#);
            ("TypeReference", fields)
        }
        NodeKind::TypeParameter { name } => {
            let name = name_json(src, arena, *name)?;
            let fields = format!(
                r#"["modifiers",null],["name",{name}],["constraint",null],["default",null],["expression",null]"#
            );
            ("TypeParameter", fields)
        }
        NodeKind::Parameter { name, annotation } => {
            let name = name_json(src, arena, *name)?;
            let ty = match annotation {
                Some(id) => child_json(src, arena, *id)?,
                None => String::from("null"),
            };
            let fields = format!(
                r#"["modifiers",null],["dotDotDotToken",null],["name",{name}],["questionToken",null],["type",{ty}],["initializer",null]"#
            );
            ("Parameter", fields)
        }
        NodeKind::NumericLiteral
        | NodeKind::RegularExpressionLiteral
        | NodeKind::ParenthesizedExpression { .. }
        | NodeKind::SlashToken
        | NodeKind::GreaterThanGreaterThanToken
        | NodeKind::EqualsGreaterThanToken
        | NodeKind::BinaryExpression { .. }
        | NodeKind::PropertyAccessExpression { .. }
        | NodeKind::CallExpression { .. }
        | NodeKind::ArrowFunction { .. }
        | NodeKind::JsxSelfClosingElement { .. }
        | NodeKind::JsxAttributes { .. }
        | NodeKind::JsxAttribute { .. }
        | NodeKind::JsxExpression { .. }
        | NodeKind::SourceFile { .. }
        | NodeKind::EndOfFileToken
        | NodeKind::VariableStatement { .. }
        | NodeKind::VariableDeclarationList { .. }
        | NodeKind::VariableDeclaration { .. }
        | NodeKind::ExpressionStatement { .. }
        | NodeKind::IfStatement { .. } => return Err(io::Error::other("unsupported node kind")),
    };
    Ok(format!(
        r#"{{"kind":"{kind}","span":[{start},{stop}],"fields":[{fields}]}}"#
    ))
}

fn append_trace(row: &mut String, log: &Trace) -> io::Result<()> {
    for index in 0..log.checkpoint() {
        let token = log.token(index).ok_or(io::ErrorKind::InvalidData)?;
        let goal = match token.goal {
            Goal::Normal => "normal",
            Goal::Regex => "regex",
            Goal::TypeDelimiter => "typeDelimiter",
            Goal::JsxTag => "jsxTag",
        };
        row.push('\u{1f}');
        row.push_str(goal);
        row.push('\t');
        row.push_str(&super::scan_row(Ok(token), token.goal)?);
    }
    Ok(())
}

fn items_json(src: &[u8], arena: &Arena, items: &Items) -> io::Result<String> {
    let Span { start, stop } = items.span;
    if start > stop || stop > src.len() {
        return Err(io::Error::other("invalid list span"));
    }
    let mut values = Vec::new();
    for &id in &items.values {
        values.push(child_json(src, arena, id)?);
    }
    let values = values.join(",");
    let trailing = items.trailing_comma;
    Ok(format!(
        r#"{{"span":[{start},{stop}],"values":[{values}],"trailingComma":{trailing}}}"#
    ))
}

fn delimited_json(src: &[u8], arena: &Arena, list: &Delimited) -> io::Result<String> {
    let Span { start, stop } = list.span;
    if start > list.items.span.start || list.items.span.stop > stop || stop > src.len() {
        return Err(io::Error::other("invalid delimiter span"));
    }
    let items = items_json(src, arena, &list.items)?;
    Ok(format!(r#"{{"span":[{start},{stop}],"items":{items}}}"#))
}

fn parsed_json(src: &[u8], arena: &Arena, parsed: &Parsed) -> io::Result<String> {
    let root = arena.node(parsed.id).ok_or(io::ErrorKind::InvalidData)?;
    if parsed.span.start != root.span.start || parsed.span.stop != root.span.stop {
        return Err(io::Error::other("mismatched root span"));
    }
    node_json(src, arena, root)
}

pub(super) fn rule_row(src: &[u8], pos: usize, mode: Mode, rule: &str) -> io::Result<String> {
    let mut parser = Parser::empty(mode);
    let mut row = match rule {
        "annotation" => {
            let parsed = parse_annotation(src, &mut parser, pos, 64)
                .map_err(|_| io::Error::other("expected an annotation"))?;
            parsed_json(src, &parser.arena, &parsed)?
        }
        "parameter_list" => {
            let list = parse_parameter_list(src, &mut parser, pos, 64)
                .map_err(|_| io::Error::other("expected a parameter list"))?;
            delimited_json(src, &parser.arena, &list)?
        }
        "type" => {
            let parsed = parse_type(src, &mut parser, pos, 64)
                .map_err(|_| io::Error::other("expected a type"))?;
            parsed_json(src, &parser.arena, &parsed)?
        }
        "type_arguments" => {
            let list = parse_type_arguments(src, &mut parser, pos, 64)
                .map_err(|_| io::Error::other("expected type arguments"))?;
            delimited_json(src, &parser.arena, &list)?
        }
        "type_parameter" => {
            let parsed = parse_type_parameter(src, &mut parser, pos, 1)
                .map_err(|_| io::Error::other("parser rule did not match"))?;
            parsed_json(src, &parser.arena, &parsed)?
        }
        "type_parameters" => {
            let list = parse_type_parameters(src, &mut parser, pos, 2)
                .map_err(|_| io::Error::other("expected type parameters"))?;
            delimited_json(src, &parser.arena, &list)?
        }
        _ => return Err(io::Error::other("unknown parser rule")),
    };
    append_trace(&mut row, &parser.log)?;
    Ok(row)
}
