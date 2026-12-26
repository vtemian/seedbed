use seedbed_python::{TextRange, TokenKind};
use seedbed_python_ast::Ast;

pub(super) fn of(ast: &Ast) -> Vec<TextRange> {
    let mut triple_quoted = Vec::new();
    let mut ranges = Vec::new();
    for token in ast.tokens() {
        if token.kind == TokenKind::String && is_triple_quoted(ast.text(token.range)) {
            ranges.push(token.range);
        } else if token.kind == TokenKind::FstringStart {
            triple_quoted.push(is_triple_quoted(ast.text(token.range)));
        } else if token.kind == TokenKind::TstringStart {
            triple_quoted.push(false);
        } else if token.kind == TokenKind::FstringMiddle && triple_quoted.last() == Some(&true) {
            ranges.push(token.range);
        } else if token.kind == TokenKind::FstringEnd || token.kind == TokenKind::TstringEnd {
            triple_quoted.pop();
        }
    }
    ranges
}

fn is_triple_quoted(text: &str) -> bool {
    let body = text.trim_start_matches(|character: char| character.is_ascii_alphabetic());
    body.starts_with("\"\"\"") || body.starts_with("'''")
}
