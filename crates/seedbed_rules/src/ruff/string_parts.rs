use seedbed_python::{NodeId, TextRange, TokenKind};
use seedbed_python_ast::Ast;

#[derive(Clone, Copy)]
pub(super) struct Literal<'source> {
    pub(super) prefix: &'source str,
    pub(super) quote: &'source str,
    pub(super) content: &'source str,
}

impl Literal<'_> {
    pub(super) fn is_raw(self) -> bool {
        self.prefix.contains(['r', 'R'])
    }
}

pub(super) fn of(ast: &Ast, node: NodeId) -> impl Iterator<Item = TextRange> + '_ {
    let range = ast.range(node);
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    tokens
        .iter()
        .skip(first)
        .take_while(move |token| token.range.start < range.end)
        .filter(|token| token.kind == TokenKind::String)
        .map(|token| token.range)
}

pub(super) fn split(text: &str) -> Option<Literal<'_>> {
    let at = text.find(['\'', '"'])?;
    let (prefix, quoted) = text.split_at_checked(at)?;
    let width = if quoted.starts_with("\"\"\"") || quoted.starts_with("'''") {
        3
    } else {
        1
    };
    let quote = quoted.get(..width)?;
    let content = quoted.get(width..quoted.len().checked_sub(width)?)?;
    Some(Literal {
        prefix,
        quote,
        content,
    })
}
