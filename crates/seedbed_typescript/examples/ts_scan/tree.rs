#[path = "tree/full.rs"]
mod full;

use std::fmt::Write;
use std::io;

use seedbed_typescript::{
    Arena, CheckError, CheckedError, Delimited, Goal, Items, MAX_DEPTH, Mode, Node, NodeId,
    NodeKind, ParseError, Parsed, Parser, Radix, Span, TokenKind, Trace, parse_annotation,
    parse_arrow_function, parse_assignment_expression, parse_concise_body,
    parse_conditional_expression, parse_expression, parse_file, parse_jsx_attribute,
    parse_jsx_self_closing_element, parse_left_hand_side, parse_multiplicative,
    parse_parameter_list, parse_primary_expression, parse_shift, parse_statement, parse_type,
    parse_type_arguments, parse_type_parameter, parse_type_parameters, parse_variable_statement,
    replay_unit, scan_numeric_literal, scan_string_literal,
};

fn quote(text: &str) -> io::Result<String> {
    let mut quoted = String::from("\"");
    for unit in text.encode_utf16() {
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

fn optional_items(src: &[u8], arena: &Arena, list: Option<&Items>) -> io::Result<String> {
    match list {
        Some(items) => items_json(src, arena, items),
        None => Ok(String::from("null")),
    }
}

struct Fields<'a> {
    src: &'a [u8],
    arena: &'a Arena,
}

fn spelling(src: &[u8], span: Span) -> io::Result<String> {
    let bytes = src
        .get(span.start..span.stop)
        .ok_or(io::ErrorKind::InvalidData)?;
    quote(str::from_utf8(bytes).map_err(io::Error::other)?)
}

fn identifier_value(src: &[u8], span: Span) -> io::Result<String> {
    let mut value = String::new();
    let mut pos = span.start;
    if pos == span.stop {
        return Err(io::ErrorKind::InvalidData.into());
    }
    while pos < span.stop {
        let unit = replay_unit(src, pos, span.stop).ok_or(io::ErrorKind::InvalidData)?;
        if unit.next <= pos || unit.next > span.stop {
            return Err(io::ErrorKind::InvalidData.into());
        }
        value.push(char::from_u32(unit.value).ok_or(io::ErrorKind::InvalidData)?);
        pos = unit.next;
    }
    quote(&value)
}

fn numeric_flags(src: &[u8], span: Span) -> io::Result<u16> {
    let Ok(Some(number)) = scan_numeric_literal(src, span.start) else {
        return Err(io::ErrorKind::InvalidData.into());
    };
    if number.bigint || number.stop != span.stop {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let mut flags = match number.radix {
        Radix::Decimal => 0,
        Radix::Hex => 64,
        Radix::Binary => 128,
        Radix::Octal => 256,
    };
    if number.exponent.is_some() {
        flags |= 16;
    }
    if number.separated {
        flags |= 512;
    }
    Ok(flags)
}

fn string_units(src: &[u8], span: Span) -> io::Result<(String, bool)> {
    let Ok(Some(literal)) = scan_string_literal(src, span.start) else {
        return Err(io::ErrorKind::InvalidData.into());
    };
    if literal.span.start != span.start || literal.span.stop != span.stop {
        return Err(io::ErrorKind::InvalidData.into());
    }
    Ok((super::string_value(src, &literal)?, literal.flags.braced))
}

impl Fields<'_> {
    fn spelling(&self, span: Span) -> io::Result<String> {
        let text = spelling(self.src, span)?;
        Ok(format!(r#"["spelling",{text}]"#))
    }

    fn identifier(&self, span: Span) -> io::Result<String> {
        let text = self.spelling(span)?;
        let value = identifier_value(self.src, span)?;
        Ok(format!(r#"{text},["value",{value}]"#))
    }

    fn number(&self, span: Span) -> io::Result<String> {
        let flags = numeric_flags(self.src, span)?;
        let text = self.spelling(span)?;
        Ok(format!(r#"{text},["numericLiteralFlags",{flags}]"#))
    }

    fn string(&self, span: Span) -> io::Result<String> {
        let (value, extended) = string_units(self.src, span)?;
        let text = self.spelling(span)?;
        Ok(format!(
            r#"{text},["value",[{value}]],["singleQuote",null],["hasExtendedUnicodeEscape",{extended}]"#
        ))
    }

    fn reference(&self, name: NodeId, arguments: Option<&Items>) -> io::Result<String> {
        let name = name_json(self.src, self.arena, name)?;
        let args = optional_items(self.src, self.arena, arguments)?;
        Ok(format!(r#"["typeName",{name}],["typeArguments",{args}]"#))
    }

    fn optional(&self, child: Option<NodeId>) -> io::Result<String> {
        match child {
            Some(id) => child_json(self.src, self.arena, id),
            None => Ok(String::from("null")),
        }
    }

    fn type_parameter(&self, name: NodeId) -> io::Result<String> {
        let name = name_json(self.src, self.arena, name)?;
        Ok(format!(
            r#"["modifiers",null],["name",{name}],["constraint",null],["default",null],["expression",null]"#
        ))
    }

    fn parameter(&self, name: NodeId, annotation: Option<NodeId>) -> io::Result<String> {
        let name = name_json(self.src, self.arena, name)?;
        let ty = self.optional(annotation)?;
        Ok(format!(
            r#"["modifiers",null],["dotDotDotToken",null],["name",{name}],["questionToken",null],["type",{ty}],["initializer",null]"#
        ))
    }

    fn binary(&self, lhs: NodeId, op: NodeId, rhs: NodeId) -> io::Result<String> {
        let left = child_json(self.src, self.arena, lhs)?;
        let op = child_json(self.src, self.arena, op)?;
        let right = child_json(self.src, self.arena, rhs)?;
        Ok(format!(
            r#"["left",{left}],["operatorToken",{op}],["right",{right}]"#
        ))
    }

    fn property(&self, base: NodeId, name: NodeId) -> io::Result<String> {
        let base = child_json(self.src, self.arena, base)?;
        let name = name_json(self.src, self.arena, name)?;
        Ok(format!(
            r#"["expression",{base}],["questionDotToken",null],["name",{name}]"#
        ))
    }

    fn attribute(&self, name: NodeId, value: NodeId) -> io::Result<String> {
        let name = name_json(self.src, self.arena, name)?;
        let value = child_json(self.src, self.arena, value)?;
        Ok(format!(r#"["name",{name}],["initializer",{value}]"#))
    }

    fn arrow(
        &self,
        types: &Items,
        params: &Items,
        arrow: NodeId,
        body: NodeId,
    ) -> io::Result<String> {
        let types = items_json(self.src, self.arena, types)?;
        let params = items_json(self.src, self.arena, params)?;
        let arrow = child_json(self.src, self.arena, arrow)?;
        let body = child_json(self.src, self.arena, body)?;
        Ok(format!(
            r#"["modifiers",null],["typeParameters",{types}],["parameters",{params}],["type",null],["equalsGreaterThanToken",{arrow}],["body",{body}],["typeArguments",null]"#
        ))
    }

    fn call(&self, base: NodeId, types: Option<&Items>, args: &Items) -> io::Result<String> {
        let base = child_json(self.src, self.arena, base)?;
        let types = optional_items(self.src, self.arena, types)?;
        let args = items_json(self.src, self.arena, args)?;
        Ok(format!(
            r#"["expression",{base}],["questionDotToken",null],["typeArguments",{types}],["arguments",{args}]"#
        ))
    }

    fn element(&self, tag: NodeId, types: Option<&Items>, attrs: NodeId) -> io::Result<String> {
        let tag = self.arena.node(tag).ok_or(io::ErrorKind::InvalidData)?;
        if !matches!(tag.kind, NodeKind::Identifier | NodeKind::ThisKeyword) {
            return Err(io::Error::other("expected a JSX tag name"));
        }
        let name = node_json(self.src, self.arena, tag)?;
        let types = optional_items(self.src, self.arena, types)?;
        let attrs = child_json(self.src, self.arena, attrs)?;
        Ok(format!(
            r#"["tagName",{name}],["typeArguments",{types}],["attributes",{attrs}]"#
        ))
    }

    fn expression(&self, value: NodeId) -> io::Result<String> {
        let value = child_json(self.src, self.arena, value)?;
        Ok(format!(r#"["expression",{value}]"#))
    }

    fn jsx_expression(&self, value: NodeId) -> io::Result<String> {
        let expr = self.expression(value)?;
        Ok(format!(r#"["dotDotDotToken",null],{expr}"#))
    }

    fn source_file(&self, statements: &Items, eof: NodeId) -> io::Result<String> {
        let statements = items_json(self.src, self.arena, statements)?;
        let eof = child_json(self.src, self.arena, eof)?;
        Ok(format!(
            r#"["statements",{statements}],["endOfFileToken",{eof}]"#
        ))
    }

    fn variable_statement(&self, list: NodeId) -> io::Result<String> {
        let list = child_json(self.src, self.arena, list)?;
        Ok(format!(r#"["modifiers",null],["declarationList",{list}]"#))
    }

    fn declaration_list(&self, keyword: TokenKind, declarations: &Items) -> io::Result<String> {
        if keyword != TokenKind::KwConst {
            return Err(io::Error::other("unexpected declaration keyword"));
        }
        let decls = items_json(self.src, self.arena, declarations)?;
        Ok(format!(r#"["keyword","const"],["declarations",{decls}]"#))
    }

    fn declaration(
        &self,
        name: NodeId,
        annotation: Option<NodeId>,
        init: NodeId,
    ) -> io::Result<String> {
        let name = name_json(self.src, self.arena, name)?;
        let ty = self.optional(annotation)?;
        let value = child_json(self.src, self.arena, init)?;
        Ok(format!(
            r#"["name",{name}],["exclamationToken",null],["type",{ty}],["initializer",{value}]"#
        ))
    }

    fn if_statement(
        &self,
        condition: NodeId,
        yes: NodeId,
        otherwise: Option<NodeId>,
    ) -> io::Result<String> {
        let test = child_json(self.src, self.arena, condition)?;
        let yes = child_json(self.src, self.arena, yes)?;
        let no = self.optional(otherwise)?;
        Ok(format!(
            r#"["expression",{test}],["thenStatement",{yes}],["elseStatement",{no}]"#
        ))
    }
}

fn node_json(src: &[u8], arena: &Arena, node: &Node) -> io::Result<String> {
    let Span { start, stop } = node.span;
    if start > stop || stop > src.len() {
        return Err(io::Error::other("invalid node span"));
    }
    let view = Fields { src, arena };
    let (kind, fields) = match &node.kind {
        NodeKind::Identifier => ("Identifier", view.identifier(node.span)?),
        NodeKind::NumberKeyword => ("NumberKeyword", String::new()),
        NodeKind::ThisKeyword => ("ThisKeyword", String::new()),
        NodeKind::TypeReference { name, arguments } => {
            ("TypeReference", view.reference(*name, arguments.as_ref())?)
        }
        NodeKind::TypeParameter { name } => ("TypeParameter", view.type_parameter(*name)?),
        NodeKind::Parameter { name, annotation } => {
            ("Parameter", view.parameter(*name, *annotation)?)
        }
        NodeKind::NumericLiteral => ("NumericLiteral", view.number(node.span)?),
        NodeKind::BigIntLiteral => ("BigIntLiteral", view.spelling(node.span)?),
        NodeKind::StringLiteral => ("StringLiteral", view.string(node.span)?),
        NodeKind::RegularExpressionLiteral => {
            ("RegularExpressionLiteral", view.spelling(node.span)?)
        }
        NodeKind::ParenthesizedExpression { value } => {
            ("ParenthesizedExpression", view.expression(*value)?)
        }
        NodeKind::SlashToken => ("SlashToken", String::new()),
        NodeKind::GreaterThanGreaterThanToken => ("GreaterThanGreaterThanToken", String::new()),
        NodeKind::EqualsGreaterThanToken => ("EqualsGreaterThanToken", String::new()),
        NodeKind::BinaryExpression { lhs, op, rhs } => {
            ("BinaryExpression", view.binary(*lhs, *op, *rhs)?)
        }
        NodeKind::PropertyAccessExpression { base, name } => {
            ("PropertyAccessExpression", view.property(*base, *name)?)
        }
        NodeKind::CallExpression { base, types, args } => {
            ("CallExpression", view.call(*base, types.as_ref(), args)?)
        }
        NodeKind::ArrowFunction {
            types,
            params,
            arrow,
            body,
        } => ("ArrowFunction", view.arrow(types, params, *arrow, *body)?),
        NodeKind::JsxSelfClosingElement {
            tag_name,
            types,
            attrs,
        } => (
            "JsxSelfClosingElement",
            view.element(*tag_name, types.as_ref(), *attrs)?,
        ),
        NodeKind::JsxAttributes { properties } => {
            let props = items_json(src, arena, properties)?;
            ("JsxAttributes", format!(r#"["properties",{props}]"#))
        }
        NodeKind::JsxAttribute { name, value } => ("JsxAttribute", view.attribute(*name, *value)?),
        NodeKind::JsxExpression { value } => ("JsxExpression", view.jsx_expression(*value)?),
        NodeKind::SourceFile {
            statements,
            end_of_file,
        } => ("SourceFile", view.source_file(statements, *end_of_file)?),
        NodeKind::EndOfFileToken => ("EndOfFileToken", String::new()),
        NodeKind::VariableStatement { declaration_list } => (
            "VariableStatement",
            view.variable_statement(*declaration_list)?,
        ),
        NodeKind::VariableDeclarationList {
            keyword,
            declarations,
        } => (
            "VariableDeclarationList",
            view.declaration_list(*keyword, declarations)?,
        ),
        NodeKind::VariableDeclaration {
            name,
            annotation,
            initializer,
        } => (
            "VariableDeclaration",
            view.declaration(*name, *annotation, *initializer)?,
        ),
        NodeKind::ExpressionStatement { value } => {
            ("ExpressionStatement", view.expression(*value)?)
        }
        NodeKind::IfStatement {
            condition,
            yes,
            otherwise,
        } => (
            "IfStatement",
            view.if_statement(*condition, *yes, *otherwise)?,
        ),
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
            Goal::TemplateStart => "templateStart",
            Goal::TemplateContinuation => "templateContinuation",
            Goal::TaggedTemplateContinuation => "taggedTemplateContinuation",
            Goal::JsxChild => "jsxChild",
            Goal::JsxAttribute => "jsxAttribute",
            Goal::JsdocNamepath => "jsdocNamepath",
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

fn run_file(src: &[u8], mode: Mode, checked: bool) -> io::Result<String> {
    let result = if checked {
        seedbed_typescript::parse_checked(src, mode)
    } else {
        seedbed_typescript::parse(src, mode).map_err(CheckedError::Parse)
    };
    let (kind, offset) = match result {
        Ok(tree) => {
            let mut row = child_json(src, &tree.arena, tree.root)?;
            append_trace(&mut row, &tree.log)?;
            return Ok(row);
        }
        Err(CheckedError::Parse(error)) => match error {
            ParseError::SyntaxError { offset } => ("syntaxError", offset),
            ParseError::Lexical(error) => super::lex_error(error),
            ParseError::Miss => return Err(io::Error::other("whole-file parser missed")),
            ParseError::Exhausted => return Ok(String::from(r#"{"error":"exhausted"}"#)),
            ParseError::TooLarge => return Err(io::Error::other("parser capacity exceeded")),
        },
        Err(CheckedError::Check(error)) => match error {
            CheckError::DuplicateJsxAttribute { offset } => ("duplicateJsxAttribute", offset),
            CheckError::InvalidTree => return Err(io::Error::other("invalid tree during checks")),
            CheckError::InvalidSpan => return Err(io::Error::other("invalid span during checks")),
        },
    };
    Ok(format!(r#"{{"error":"{kind}","offset":{offset}}}"#))
}

pub(super) fn rule_row(src: &[u8], pos: usize, mode: Mode, rule: &str) -> io::Result<String> {
    if let Some(request) = rule.strip_prefix("full/") {
        return full::rule_row(src, pos, mode, request);
    }
    if matches!(rule, "run_file" | "run_checks") {
        if pos != 0 {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        return run_file(src, mode, rule == "run_checks");
    }
    let mut parser = Parser::empty(mode);
    let mut row = match rule {
        "file" => {
            let items = parse_file(src, &mut parser, pos, MAX_DEPTH)
                .map_err(|_| io::Error::other(format!("expected file elements at {pos}")))?;
            items_json(src, &parser.arena, &items)?
        }
        "annotation" => {
            let parsed = parse_annotation(src, &mut parser, pos, MAX_DEPTH)
                .map_err(|_| io::Error::other("expected an annotation"))?;
            parsed_json(src, &parser.arena, &parsed)?
        }
        "parameter_list" => {
            let list = parse_parameter_list(src, &mut parser, pos, MAX_DEPTH)
                .map_err(|_| io::Error::other("expected a parameter list"))?;
            delimited_json(src, &parser.arena, &list)?
        }
        "type" => {
            let parsed = parse_type(src, &mut parser, pos, MAX_DEPTH)
                .map_err(|_| io::Error::other("expected a type"))?;
            parsed_json(src, &parser.arena, &parsed)?
        }
        "type_arguments" => {
            let list = parse_type_arguments(src, &mut parser, pos, MAX_DEPTH)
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
        _ => {
            let parse: fn(&[u8], &mut Parser, usize, usize) -> _ = match rule {
                "statement" => parse_statement,
                "variable_statement" => parse_variable_statement,
                "expression" => parse_expression,
                "assignment_expression" => parse_assignment_expression,
                "arrow_function" => parse_arrow_function,
                "concise_body" => parse_concise_body,
                "conditional_expression" => parse_conditional_expression,
                "shift" => parse_shift,
                "multiplicative" => parse_multiplicative,
                "left_hand_side" => parse_left_hand_side,
                "primary_expression" => parse_primary_expression,
                "jsx_self_closing_element" => parse_jsx_self_closing_element,
                "jsx_attribute" => parse_jsx_attribute,
                _ => return Err(io::Error::other("unknown parser rule")),
            };
            let parsed = parse(src, &mut parser, pos, MAX_DEPTH)
                .map_err(|_| io::Error::other(format!("expected {rule} at {pos}")))?;
            parsed_json(src, &parser.arena, &parsed)?
        }
    };
    append_trace(&mut row, &parser.log)?;
    Ok(row)
}

#[cfg(test)]
#[path = "tree/tests.rs"]
mod tests;
