use super::angle_list::previous;
use super::signatures::parent;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, ListMeta, Tag, header, items};
use crate::parser::full::{DeclarationKind, SourceFile};
use crate::text::Span;

pub struct Hits {
    pub empty: Option<Span>,
    pub trailing_comma: Option<Span>,
    pub resource_in: Option<Span>,
    pub ambient_resource: Option<Span>,
    pub case_resource: Option<Span>,
}

enum Fault {
    Loop,
    Ambient,
    Case,
    Allowed,
}

pub(super) fn list(tag: Tag) -> bool {
    matches!(tag, Tag::VariableDeclarationList)
}

pub(super) fn statement(tag: Tag) -> bool {
    matches!(tag, Tag::VariableStatement)
}

pub(super) fn for_in(tag: Tag) -> bool {
    matches!(tag, Tag::ForInStatement)
}

fn clause(tag: Tag) -> bool {
    matches!(tag, Tag::CaseClause | Tag::DefaultClause)
}

pub(super) fn resource(kind: DeclarationKind) -> bool {
    matches!(kind, DeclarationKind::Using | DeclarationKind::AwaitUsing)
}

pub(super) fn in_clause(file: &SourceFile, path: &Stack) -> bool {
    if let Some(owner) = parent(path, 1)
        && let Some(info) = header(file, owner)
    {
        return clause(info.tag);
    }
    false
}

pub(super) fn declared(info: &Header) -> bool {
    match info.flags.declaration {
        Some(kind) => resource(kind),
        None => false,
    }
}

fn fault(file: &SourceFile, path: &Stack, info: &Header) -> Fault {
    if declared(info)
        && let Some(owner) = parent(path, 0)
        && let Some(outer) = header(file, owner)
    {
        if for_in(outer.tag) {
            return Fault::Loop;
        }
        if statement(outer.tag) && in_clause(file, path) {
            return Fault::Case;
        }
        if info.flags.ambient {
            return Fault::Ambient;
        }
    }
    Fault::Allowed
}

fn blank(xs: &ListMeta) -> Option<Span> {
    if xs.count == 0 {
        return Some(xs.span);
    }
    None
}

pub(super) fn trailing(xs: &ListMeta) -> Option<Span> {
    if xs.trailing_comma {
        let stop = xs.span.stop;
        return Some(Span {
            start: previous(stop),
            stop,
        });
    }
    None
}

fn located(empty: Option<Span>, trailing_comma: Option<Span>, fault: &Fault, span: Span) -> Hits {
    let mut hits = Hits {
        empty,
        trailing_comma,
        resource_in: None,
        ambient_resource: None,
        case_resource: None,
    };
    match fault {
        Fault::Loop => hits.resource_in = Some(span),
        Fault::Ambient => hits.ambient_resource = Some(span),
        Fault::Case => hits.case_resource = Some(span),
        Fault::Allowed => {}
    }
    hits
}

pub(crate) fn check_variable_list(file: &SourceFile, node: Handle, path: &Stack) -> Hits {
    if let Some(info) = header(file, node)
        && list(info.tag)
        && let Some(xs) = items(file, node, 0)
    {
        let fault = fault(file, path, &info);
        return located(blank(&xs), trailing(&xs), &fault, info.span);
    }
    located(None, None, &Fault::Allowed, Span { start: 0, stop: 0 })
}

#[cfg(test)]
#[path = "../../tests/unit/check/variable_tests.rs"]
mod tests;
