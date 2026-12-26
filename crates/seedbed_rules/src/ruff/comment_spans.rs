use seedbed_python::{TextRange, TokenKind};
use seedbed_python_ast::Ast;

pub(super) fn has_comments(ast: &Ast, range: TextRange) -> bool {
    let start = line_start(ast, range.start);
    let before = ast.text(TextRange {
        start,
        end: range.start,
    });
    let start = if before.trim().is_empty() {
        start
    } else {
        range.start
    };
    let end = line_end(ast, range.end);
    let after = ast.text(TextRange {
        start: range.end,
        end,
    });
    let after = after.trim_start();
    let end = if after.is_empty() || after.starts_with('#') {
        end
    } else {
        range.end
    };
    comments_between(ast, start, end).next().is_some()
}

pub(super) fn comments_between(ast: &Ast, start: usize, end: usize) -> impl Iterator<Item = &str> {
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < start);
    tokens[first..]
        .iter()
        .take_while(move |token| token.range.end <= end)
        .filter(|token| token.kind == TokenKind::Comment)
        .map(|token| ast.text(token.range))
}

pub(super) fn line_start(ast: &Ast, offset: usize) -> usize {
    let before = ast.source().get(..offset).unwrap_or_default();
    before.rfind(['\n', '\r']).map_or(0, |at| at + 1)
}

pub(super) fn line_end(ast: &Ast, offset: usize) -> usize {
    let after = ast.source().get(offset..).unwrap_or_default();
    after
        .find(['\n', '\r'])
        .map_or_else(|| ast.source().len(), |at| offset + at)
}
