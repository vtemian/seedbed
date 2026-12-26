use seedbed_python::{NodeId, TextRange, TokenKind};

use crate::run::FileContext;

pub(super) fn with_at(file: &FileContext<'_>, decorator: NodeId) -> TextRange {
    let range = file.ast.range(decorator);
    let tokens = file.ast.tokens();
    let before = tokens.partition_point(|token| token.range.start < range.start);
    let start = tokens[..before]
        .iter()
        .rev()
        .find(|token| token.kind == TokenKind::At)
        .map_or(range.start, |token| token.range.start);
    TextRange {
        start,
        end: range.end,
    }
}
