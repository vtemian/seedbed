use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{Tag, child, header};
use crate::text::Span;

fn named(tag: Tag) -> bool {
    matches!(tag, Tag::NamedTupleMember)
}

fn rest(tag: Tag) -> bool {
    matches!(tag, Tag::RestType)
}

fn optional(tag: Tag) -> bool {
    matches!(tag, Tag::OptionalType)
}

fn rest_member(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    rest(tag) || (named(tag) && child(file, node, 0, 0).is_some())
}

fn optional_member(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    optional(tag) || (named(tag) && child(file, node, 2, 0).is_some())
}

enum Problem {
    Trailing(Span),
    Misplaced(Span),
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn bad_type(file: &SourceFile, node: Handle) -> Option<Problem> {
    let Some(ty) = child(file, node, 3, 0) else {
        return None;
    };
    let Some(info) = header(file, ty) else {
        return None;
    };
    if optional(info.tag) {
        return Some(Problem::Trailing(info.span));
    }
    if rest(info.tag) {
        return Some(Problem::Misplaced(info.span));
    }
    None
}

pub struct Hits {
    pub optional_rest: Option<Span>,
    pub trailing: Option<Span>,
    pub misplaced: Option<Span>,
}

fn slots(issue: Option<Problem>, optional_rest: Option<Span>) -> Hits {
    let mut hits = Hits {
        optional_rest,
        trailing: None,
        misplaced: None,
    };
    match issue {
        Some(Problem::Trailing(span)) => hits.trailing = Some(span),
        Some(Problem::Misplaced(span)) => hits.misplaced = Some(span),
        None => {}
    }
    hits
}

fn optional_rest(file: &SourceFile, node: Handle, tag: Tag, span: Span) -> Option<Span> {
    if rest_member(file, node, tag) && optional_member(file, node, tag) {
        Some(span)
    } else {
        None
    }
}

#[must_use]
pub fn check_tuple_check(file: &SourceFile, node: Handle) -> Hits {
    let Some(info) = header(file, node) else {
        return slots(None, None);
    };
    if named(info.tag) {
        let extra = optional_rest(file, node, info.tag, info.span);
        return slots(bad_type(file, node), extra);
    }
    slots(None, None)
}

#[cfg(test)]
#[path = "tuple_tests.rs"]
mod tests;
