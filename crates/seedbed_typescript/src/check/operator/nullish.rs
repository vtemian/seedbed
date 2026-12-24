use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Tag, child, header};
use crate::text::Span;

#[derive(Clone, Copy)]
enum Token {
    Question,
    Or,
    And,
    Logical,
}

fn accepts(tag: Tag, token: Token) -> bool {
    match token {
        Token::Question => matches!(tag, Tag::QuestionQuestionToken),
        Token::Or => matches!(tag, Tag::BarBarToken),
        Token::And => matches!(tag, Tag::AmpersandAmpersandToken),
        Token::Logical => matches!(tag, Tag::BarBarToken | Tag::AmpersandAmpersandToken),
    }
}

fn binary(tag: Tag) -> bool {
    matches!(tag, Tag::BinaryExpression)
}

fn symbol(file: &SourceFile, node: Handle, token: Token) -> bool {
    if let Some(op) = child(file, node, 1, 0)
        && let Some(info) = header(file, op)
    {
        return accepts(info.tag, token);
    }
    false
}

fn outer(file: &SourceFile, parent: Handle) -> Option<Span> {
    if symbol(file, parent, Token::Or)
        && let Some(left) = child(file, parent, 0, 0)
        && let Some(info) = header(file, left)
        && binary(info.tag)
    {
        return Some(info.span);
    }
    None
}

fn right(file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(child) = child(file, node, 2, 0)
        && let Some(info) = header(file, child)
        && binary(info.tag)
        && symbol(file, child, Token::And)
    {
        return Some(info.span);
    }
    None
}

fn ungrouped(file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(left) = child(file, node, 0, 0)
        && let Some(info) = header(file, left)
    {
        if binary(info.tag) {
            if symbol(file, left, Token::Logical) {
                return Some(info.span);
            }
            return None;
        }
        return right(file, node);
    }
    None
}

fn parent(file: &SourceFile, node: Handle, path: &Stack) -> Option<Span> {
    if let Some(frame) = path.ancestor(0)
        && let Some(info) = header(file, frame.parent)
    {
        if binary(info.tag) {
            return outer(file, frame.parent);
        }
        return ungrouped(file, node);
    }
    None
}

pub(super) fn check(file: &SourceFile, node: Handle, path: &Stack) -> Option<Span> {
    if let Some(info) = header(file, node)
        && binary(info.tag)
        && symbol(file, node, Token::Question)
    {
        return parent(file, node, path);
    }
    None
}
