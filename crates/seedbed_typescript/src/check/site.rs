use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Role};
use crate::parser::full::check_view::{Value, field};
use crate::token::TokenKind;

pub(super) fn token(file: &SourceFile, node: Handle) -> Option<TokenKind> {
    if let Some(slot) = field(file, node, 0)
        && let Value::Token(kind) = slot.value
    {
        return kind;
    }
    None
}

pub(super) fn role(value: Role, key: usize) -> bool {
    value.0 == key
}
