use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, TextRange, Token, TokenKind};
use seedbed_python_ast::Ast;

enum Step {
    Visit(NodeId),
    Combine(Join, usize),
}

#[derive(Clone, Copy)]
enum Join {
    Operands,
    Choices,
}

pub(super) fn is_of_strings(ast: &Ast, expression: NodeId) -> bool {
    let mut steps = vec![Step::Visit(expression)];
    let mut answers: Vec<Option<bool>> = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(node) => visit(ast, node, &mut steps, &mut answers),
            Step::Combine(join, count) => {
                let parts = answers.split_off(answers.len().saturating_sub(count));
                answers.push(combined(join, &parts));
            }
        }
    }
    answers.pop().flatten() == Some(true)
}

fn combined(join: Join, parts: &[Option<bool>]) -> Option<bool> {
    let decisive = match join {
        Join::Operands => [false, true],
        Join::Choices => [true, false],
    };
    let [first, second] = decisive;
    if matches!(join, Join::Operands) {
        if parts.contains(&Some(first)) {
            return Some(first);
        }
        return parts.contains(&Some(second)).then_some(second);
    }
    if parts.contains(&Some(first)) {
        return Some(first);
    }
    parts
        .iter()
        .all(|part| *part == Some(second))
        .then_some(second)
}

fn visit(ast: &Ast, node: NodeId, steps: &mut Vec<Step>, answers: &mut Vec<Option<bool>>) {
    let NodeKind::Expr(expression) = ast.kind(node) else {
        answers.push(None);
        return;
    };
    let mut join = |join: Join, parts: &[NodeId]| {
        steps.push(Step::Combine(join, parts.len()));
        steps.extend(parts.iter().map(|part| Step::Visit(*part)));
    };
    match expression {
        Expr::BinOp { left, right, .. } => join(Join::Operands, &[*left, *right]),
        Expr::IfExp { body, orelse, .. } => join(Join::Choices, &[*body, *orelse]),
        Expr::BoolOp { values, .. } => join(Join::Choices, ast.list(*values)),
        Expr::NamedExpr { value, .. } => steps.push(Step::Visit(*value)),
        Expr::UnaryOp { operand, .. } => steps.push(Step::Visit(*operand)),
        Expr::JoinedStr { .. } => answers.push(Some(true)),
        Expr::Constant { value, .. } => answers.push(Some(matches!(value.kind, LiteralKind::Str))),
        Expr::Call { .. } | Expr::Subscript { .. } | Expr::Attribute { .. } | Expr::Name { .. } => {
            answers.push(None);
        }
        Expr::Lambda { .. }
        | Expr::List { .. }
        | Expr::Tuple { .. }
        | Expr::Dict { .. }
        | Expr::Set { .. }
        | Expr::GeneratorExp { .. }
        | Expr::Yield { .. }
        | Expr::YieldFrom { .. }
        | Expr::Await { .. }
        | Expr::Starred { .. }
        | Expr::Slice { .. }
        | Expr::ListComp { .. }
        | Expr::SetComp { .. }
        | Expr::DictComp { .. }
        | Expr::Compare { .. }
        | Expr::TemplateStr { .. }
        | Expr::FormattedValue { .. }
        | Expr::Interpolation { .. } => answers.push(Some(false)),
    }
}

struct Writer<'ast> {
    ast: &'ast Ast,
    text: String,
    is_after_operand: bool,
    strings: usize,
}

pub(super) fn unparsed(ast: &Ast, node: NodeId) -> String {
    let range = ast.range(node);
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    let mut writer = Writer {
        ast,
        text: String::new(),
        is_after_operand: false,
        strings: 0,
    };
    for token in tokens.iter().skip(first) {
        if token.range.start >= range.end {
            break;
        }
        writer.write(token);
    }
    writer.text
}

impl Writer<'_> {
    fn space(&mut self) {
        if !self.text.ends_with(' ') {
            self.text.push(' ');
        }
    }

    fn write(&mut self, token: &Token) {
        let source = self.ast.text(token.range);
        let kind = token.kind;
        if matches!(
            kind,
            TokenKind::Comment | TokenKind::NonLogicalNewline | TokenKind::Newline
        ) {
            return;
        }
        if matches!(kind, TokenKind::String) {
            self.string(token.range);
        } else if matches!(kind, TokenKind::FstringStart) {
            self.separate();
            self.text.push_str("f'");
            self.strings += 1;
            self.is_after_operand = false;
        } else if matches!(kind, TokenKind::FstringMiddle) {
            self.middle(source);
        } else if matches!(kind, TokenKind::FstringEnd) {
            self.text.push('\'');
            self.strings = self.strings.saturating_sub(1);
            self.is_after_operand = true;
        } else {
            self.plain(kind, source);
        }
    }

    fn middle(&mut self, source: &str) {
        for part in source.split_inclusive(['\n', '\t', '\r']) {
            let bare = part.trim_end_matches(['\n', '\t', '\r']);
            self.text.push_str(bare);
            self.text.extend(
                part.get(bare.len()..)
                    .unwrap_or_default()
                    .chars()
                    .flat_map(char::escape_default),
            );
        }
    }

    fn separate(&mut self) {
        if self.is_after_operand {
            self.space();
        }
    }

    fn string(&mut self, range: TextRange) {
        self.separate();
        let source = self.ast.text(range);
        if source.starts_with(['b', 'B']) || source.starts_with(['r', 'R']) && source.contains('b')
        {
            self.text.push_str(source);
        } else {
            self.text.push('\'');
            for character in self.ast.literal_text(range).chars() {
                push_repr(&mut self.text, character);
            }
            self.text.push('\'');
        }
        self.is_after_operand = true;
    }

    fn plain(&mut self, kind: TokenKind, source: &str) {
        let is_constant = matches!(
            kind,
            TokenKind::KwTrue | TokenKind::KwFalse | TokenKind::KwNone
        );
        let is_keyword = !is_constant && kind.name().starts_with("Kw");
        let is_binary = self.is_after_operand
            && matches!(
                source,
                "+" | "-" | "*" | "/" | "//" | "%" | "@" | "<<" | ">>" | "&" | "|" | "^" | "**"
            );
        let is_comparison = matches!(source, "==" | "!=" | "<" | ">" | "<=" | ">=" | ":=");
        if is_keyword || is_binary || is_comparison {
            self.space();
            self.text.push_str(source);
            self.space();
        } else if source == "," || source == ":" && self.strings == 0 {
            self.text.push_str(source);
            self.space();
        } else {
            if self.is_after_operand && source.starts_with(char::is_alphanumeric) {
                self.space();
            }
            self.text.push_str(source);
        }
        self.is_after_operand = is_constant
            || matches!(source, ")" | "]" | "}")
            || !is_keyword && source.starts_with(|c: char| c.is_alphanumeric() || c == '_');
    }
}

fn push_repr(text: &mut String, character: char) {
    let is_printable = !character.is_control() && (character == ' ' || !character.is_whitespace());
    if is_printable && character != '\\' {
        text.push(character);
    } else {
        text.extend(character.escape_default());
    }
}

pub(super) fn between_quotes(literal: &str) -> &str {
    let Some(opening) = literal.find(['\'', '"']) else {
        return literal;
    };
    let body = literal.get(opening..).unwrap_or_default();
    let width = if body.starts_with("\"\"\"") || body.starts_with("'''") {
        3
    } else {
        1
    };
    body.get(width..body.len().saturating_sub(width))
        .unwrap_or_default()
}
