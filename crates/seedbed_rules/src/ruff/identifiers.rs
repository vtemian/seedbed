use seedbed_python::{TokenKind, tokenize};

pub(super) fn is_identifier(name: &str) -> bool {
    tokenize(name.as_bytes()).is_ok_and(|tokens| {
        tokens.first().is_some_and(|token| {
            token.kind == TokenKind::Name && token.range.start == 0 && token.range.end == name.len()
        })
    })
}
