use crate::check::{reference, site};
use crate::parser::full::check_stack::{Handle, Role, Stack};
use crate::parser::full::check_view::{Tag, header};
use crate::parser::full::{SourceFile, roles};
use crate::token::TokenKind;

pub(super) mod path;

fn binary(t: Tag) -> bool {
    matches!(t, Tag::BinaryExpression)
}

#[derive(Clone, Copy)]
enum Test {
    Any,
    Equal,
    Compound,
}

fn compound(t: Tag) -> bool {
    matches!(
        t,
        Tag::PlusEqualsToken
            | Tag::MinusEqualsToken
            | Tag::AsteriskEqualsToken
            | Tag::AsteriskAsteriskEqualsToken
            | Tag::SlashEqualsToken
            | Tag::PercentEqualsToken
            | Tag::LessThanLessThanEqualsToken
            | Tag::GreaterThanGreaterThanEqualsToken
            | Tag::GreaterThanGreaterThanGreaterThanEqualsToken
            | Tag::AmpersandEqualsToken
            | Tag::BarEqualsToken
            | Tag::CaretEqualsToken
            | Tag::AmpersandAmpersandEqualsToken
            | Tag::BarBarEqualsToken
            | Tag::QuestionQuestionEqualsToken
    )
}

fn equal(t: Tag) -> bool {
    matches!(t, Tag::EqualsToken)
}

fn accepts(test: Test, tag: Tag) -> bool {
    match test {
        Test::Any => equal(tag) || compound(tag),
        Test::Equal => equal(tag),
        Test::Compound => compound(tag),
    }
}

fn symbol(file: &SourceFile, node: Handle, test: Test) -> bool {
    if let Some(op) = roles::read(file, node, 101) {
        return accepts(test, op.tag);
    }
    false
}

pub(super) fn assigns(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    binary(tag) && symbol(file, node, Test::Any)
}

pub(super) fn simple(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    binary(tag) && symbol(file, node, Test::Equal)
}

fn unary(tag: Tag) -> bool {
    matches!(tag, Tag::PrefixUnaryExpression)
}

fn postfix(tag: Tag) -> bool {
    matches!(tag, Tag::PostfixUnaryExpression)
}

fn change(kind: Option<TokenKind>) -> bool {
    matches!(kind, Some(TokenKind::Increment | TokenKind::Decrement))
}

pub(super) fn writes(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    if unary(tag) {
        return change(site::token(file, node));
    }
    postfix(tag)
}

pub(super) fn literal(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::ArrayLiteralExpression | Tag::ObjectLiteralExpression
    )
}

fn array_part(tag: Tag) -> bool {
    matches!(tag, Tag::ArrayLiteralExpression | Tag::SpreadElement)
}

fn property(tag: Tag) -> bool {
    matches!(tag, Tag::PropertyAssignment)
}

fn nested(tag: Tag, role: Role) -> bool {
    array_part(tag) || (property(tag) && site::role(role, 7))
}

fn candidate(tag: Tag) -> bool {
    !matches!(
        tag,
        Tag::ArrayLiteralExpression
            | Tag::ObjectLiteralExpression
            | Tag::OmittedExpression
            | Tag::SpreadElement
    )
}

fn eligible(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    if !candidate(tag) {
        return false;
    }
    if binary(tag) {
        return !symbol(file, node, Test::Equal);
    }
    true
}

fn selected(file: &SourceFile, node: Handle, stack: &Stack) -> bool {
    let Some(frame) = stack.ancestor(0) else {
        return false;
    };
    let Some(owner) = header(file, frame.parent) else {
        return false;
    };
    if binary(owner.tag) {
        if site::role(frame.role, 72)
            && let Some(info) = header(file, node)
        {
            let test = if literal(info.tag) {
                Test::Compound
            } else {
                Test::Any
            };
            return symbol(file, frame.parent, test);
        }
        return false;
    }
    if nested(owner.tag, frame.role)
        && let Some(info) = header(file, node)
        && eligible(file, node, info.tag)
    {
        return path::assigned(file, stack, 0);
    }
    false
}

pub(crate) fn check_assignment_target(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    stack: &Stack,
) -> reference::Slots {
    if selected(file, node, stack) {
        return reference::check(src, file, node);
    }
    reference::empty()
}

pub(crate) fn check_update_target(src: &[u8], file: &SourceFile, node: Handle) -> reference::Slots {
    if let Some(info) = header(file, node)
        && writes(file, node, info.tag)
        && let Some(child) = roles::first(file, node, 107)
    {
        return reference::check(src, file, child);
    }
    reference::empty()
}

#[cfg(test)]
#[path = "../../tests/unit/check/write_tests.rs"]
mod tests;
