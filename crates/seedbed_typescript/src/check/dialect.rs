use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{Tag, child, header, is_comma_token, items};
use crate::parser::full::{FileKind, SourceFile};
use crate::text::Span;

#[derive(Clone, Copy)]
pub(crate) enum Angle {
    Assertion,
    Arrow,
}

fn restricted(kind: FileKind) -> bool {
    matches!(
        kind,
        FileKind::Mts | FileKind::Cts | FileKind::Dmts | FileKind::Dcts
    )
}

fn jsx_expression(tag: Tag) -> bool {
    matches!(tag, Tag::JsxExpression)
}

fn binary_expression(tag: Tag) -> bool {
    matches!(tag, Tag::BinaryExpression)
}

fn type_parameter(tag: Tag) -> bool {
    matches!(tag, Tag::TypeParameter)
}

fn arrow_function(tag: Tag) -> bool {
    matches!(tag, Tag::ArrowFunction)
}

fn assertion_expression(tag: Tag) -> bool {
    matches!(tag, Tag::TypeAssertionExpression)
}

fn comma_operand(file: &SourceFile, expr: Handle) -> Option<Span> {
    if let Some(value) = header(file, expr)
        && binary_expression(value.tag)
        && let Some(operator) = child(file, expr, 1, 0)
        && is_comma_token(file, operator)
    {
        return Some(value.span);
    }
    None
}

fn comma(file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(info) = header(file, node)
        && jsx_expression(info.tag)
        && let Some(expr) = child(file, node, 1, 0)
    {
        return comma_operand(file, expr);
    }
    None
}

pub(crate) struct Jsx {
    pub(crate) duplicate: Option<Span>,
    pub(crate) empty: Option<Span>,
    pub(crate) comma: Option<Span>,
}

pub(crate) fn check_jsx_check(src: &[u8], file: &SourceFile, node: Handle) -> Jsx {
    let problem = super::attribute::attribute_problem(src, file, node);
    let (duplicate, empty) = match problem {
        Some((true, span)) => (Some(span), None),
        Some((false, span)) => (None, Some(span)),
        None => (None, None),
    };
    Jsx {
        duplicate,
        empty,
        comma: comma(file, node),
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn parameter(file: &SourceFile, node: Handle) -> Option<Span> {
    let Some(info) = header(file, node) else {
        return None;
    };
    if type_parameter(info.tag) && child(file, node, 2, 0).is_some() {
        return None;
    }
    Some(info.span)
}

fn arrow(file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(group) = items(file, node, 1)
        && group.count == 1
        && !group.trailing_comma
        && let Some(param) = child(file, node, 1, 0)
    {
        return parameter(file, param);
    }
    None
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub(crate) fn check_angle_check(file: &SourceFile, node: Handle, angle: Angle) -> Option<Span> {
    if !restricted(file.kind()) {
        return None;
    }
    let Some(info) = header(file, node) else {
        return None;
    };
    match angle {
        Angle::Assertion => {
            if assertion_expression(info.tag) {
                return Some(info.span);
            }
        }
        Angle::Arrow => {
            if arrow_function(info.tag) {
                return arrow(file, node);
            }
        }
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/dialect_tests.rs"]
mod tests;
