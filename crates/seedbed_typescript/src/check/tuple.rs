use alloc::boxed::Box;

use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Cursor, Handle};
use crate::parser::full::check_view::{Tag, Value, child, field, header, next};
use crate::text::Span;
use crate::token::TokenKind;

pub(super) fn tuple(tag: Tag) -> bool {
    matches!(tag, Tag::TupleType)
}

fn named(tag: Tag) -> bool {
    matches!(tag, Tag::NamedTupleMember)
}

fn rest(tag: Tag) -> bool {
    matches!(tag, Tag::RestType)
}

fn optional(tag: Tag) -> bool {
    matches!(tag, Tag::OptionalType)
}

pub(super) fn array(tag: Tag) -> bool {
    matches!(tag, Tag::ArrayType)
}

pub(super) fn grouped(tag: Tag) -> bool {
    matches!(tag, Tag::ParenthesizedType)
}

pub(super) fn operator(tag: Tag) -> bool {
    matches!(tag, Tag::TypeOperator)
}

pub(super) fn readonly_token(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::KwReadonly)
}

fn readonly(file: &SourceFile, node: Handle) -> bool {
    let Some(slot) = field(file, node, 0) else {
        return false;
    };
    let Value::Token(Some(kind)) = slot.value else {
        return false;
    };
    readonly_token(kind)
}

fn rest_member(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    rest(tag) || (named(tag) && child(file, node, 0, 0).is_some())
}

fn optional_member(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    optional(tag) || (named(tag) && child(file, node, 2, 0).is_some())
}

fn wrapper(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    if operator(tag) {
        return readonly(file, node);
    }
    grouped(tag) || rest_member(file, node, tag)
}

fn eligible(file: &SourceFile, node: Handle, only_rest: bool) -> bool {
    if !only_rest {
        return true;
    }
    match header(file, node) {
        Some(info) => rest_member(file, node, info.tag),
        None => false,
    }
}

pub(super) enum Work {
    End,
    Visit(Handle, Box<Self>),
    Children(Handle, Cursor, bool, Box<Self>),
}

pub(super) fn release(mut work: Work) {
    loop {
        work = match work {
            Work::End => return,
            Work::Visit(_, tail) | Work::Children(_, _, _, tail) => *tail,
        };
    }
}

fn search(file: &SourceFile, mut work: Work) -> bool {
    loop {
        work = match work {
            Work::End => return false,
            Work::Visit(node, tail) => {
                let Some(info) = header(file, node) else {
                    release(*tail);
                    return false;
                };
                if array(info.tag) {
                    release(*tail);
                    return true;
                }
                let cursor = Cursor { slot: 0, item: 0 };
                if tuple(info.tag) {
                    Work::Children(node, cursor, true, tail)
                } else if wrapper(file, node, info.tag) {
                    Work::Children(node, cursor, false, tail)
                } else {
                    *tail
                }
            }
            Work::Children(node, cursor, only_rest, tail) => match next(file, node, cursor) {
                None => *tail,
                Some(edge) => {
                    let later = Work::Children(node, edge.rest, only_rest, tail);
                    if eligible(file, edge.child, only_rest) {
                        Work::Visit(edge.child, Box::new(later))
                    } else {
                        later
                    }
                }
            },
        };
    }
}

fn array_rest(file: &SourceFile, node: Handle) -> bool {
    search(file, Work::Visit(node, Box::new(Work::End)))
}

#[derive(Clone, Copy)]
enum Problem {
    Required(Span),
    Repeated(Span),
    AfterRest(Span),
    Trailing(Span),
    Misplaced(Span),
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn order(
    file: &SourceFile,
    parent: Handle,
    mut cursor: Cursor,
    mut seen_optional: bool,
    mut seen_rest: bool,
) -> Option<Problem> {
    loop {
        let Some(edge) = next(file, parent, cursor) else {
            return None;
        };
        let node = edge.child;
        let Some(info) = header(file, node) else {
            return None;
        };
        if optional_member(file, node, info.tag) {
            if seen_rest {
                return Some(Problem::AfterRest(info.span));
            }
            seen_optional = true;
        } else if rest_member(file, node, info.tag) {
            let fixed = array_rest(file, node);
            if seen_rest && fixed {
                return Some(Problem::Repeated(info.span));
            }
            seen_rest = seen_rest || fixed;
        } else if seen_optional {
            return Some(Problem::Required(info.span));
        }
        cursor = edge.rest;
    }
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
    pub required: Option<Span>,
    pub repeated: Option<Span>,
    pub after_rest: Option<Span>,
    pub optional_rest: Option<Span>,
    pub trailing: Option<Span>,
    pub misplaced: Option<Span>,
}

fn slots(issue: Option<Problem>, optional_rest: Option<Span>) -> Hits {
    let mut hits = Hits {
        required: None,
        repeated: None,
        after_rest: None,
        optional_rest,
        trailing: None,
        misplaced: None,
    };
    match issue {
        Some(Problem::Required(span)) => hits.required = Some(span),
        Some(Problem::Repeated(span)) => hits.repeated = Some(span),
        Some(Problem::AfterRest(span)) => hits.after_rest = Some(span),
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
pub(crate) fn check_tuple_check(file: &SourceFile, node: Handle) -> Hits {
    let Some(info) = header(file, node) else {
        return slots(None, None);
    };
    if tuple(info.tag) {
        let issue = order(file, node, Cursor { slot: 0, item: 0 }, false, false);
        return slots(issue, None);
    }
    if named(info.tag) {
        let extra = optional_rest(file, node, info.tag, info.span);
        return slots(bad_type(file, node), extra);
    }
    slots(None, None)
}

#[cfg(test)]
#[path = "../../tests/unit/check/tuple_tests.rs"]
mod tests;
