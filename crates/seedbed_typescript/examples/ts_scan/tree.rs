use std::fmt::Write;
use std::io;

use seedbed_typescript::{
    Arena, Goal, Mode, Node, NodeKind, Parser, Span, Trace, parse_type_parameter,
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
        NodeKind::TypeParameter { name } => {
            let child = arena.node(*name).ok_or(io::ErrorKind::InvalidData)?;
            if !matches!(child.kind, NodeKind::Identifier) {
                return Err(io::Error::other("expected an identifier"));
            }
            let name = node_json(src, arena, child)?;
            let fields = format!(
                r#"["modifiers",null],["name",{name}],["constraint",null],["default",null],["expression",null]"#
            );
            ("TypeParameter", fields)
        }
        NodeKind::NumberKeyword
        | NodeKind::TypeReference { .. }
        | NodeKind::Parameter { .. }
        | NodeKind::NumericLiteral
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

pub(super) fn rule_row(src: &[u8], pos: usize, mode: Mode, rule: &str) -> io::Result<String> {
    let mut parser = Parser::empty(mode);
    let parsed = match rule {
        "type_parameter" => parse_type_parameter(src, &mut parser, pos, 1),
        _ => return Err(io::Error::other("unknown parser rule")),
    }
    .map_err(|_| io::Error::other("parser rule did not match"))?;
    let root = parser
        .arena
        .node(parsed.id)
        .ok_or(io::ErrorKind::InvalidData)?;
    if parsed.span.start != root.span.start || parsed.span.stop != root.span.stop {
        return Err(io::Error::other("mismatched root span"));
    }
    let mut row = node_json(src, &parser.arena, root)?;
    append_trace(&mut row, &parser.log)?;
    Ok(row)
}
