use super::accessor_check::class_like;
use super::name_chain::{self, Mode};
use super::operand;
use super::signatures::{has, parent};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::roles::{first, locate};
use crate::text::Span;

pub(super) mod marks;

fn decorator(tag: Tag) -> bool {
    matches!(tag, Tag::Decorator)
}

fn forbidden(tag: Tag) -> bool {
    !matches!(
        tag,
        Tag::Decorator | Tag::ExportKeyword | Tag::DefaultKeyword
    )
}

fn export(tag: Tag) -> bool {
    matches!(tag, Tag::ExportKeyword)
}

fn default_tag(tag: Tag) -> bool {
    matches!(tag, Tag::DefaultKeyword)
}

fn restricted(tag: Tag) -> bool {
    matches!(tag, Tag::AbstractKeyword | Tag::DeclareKeyword)
}

#[derive(Clone, Copy)]
struct Prefix {
    illegal: bool,
    exported: bool,
    first: Option<bool>,
}

#[derive(Clone, Copy)]
struct State {
    prior: Prefix,
    closed: bool,
    later: bool,
    restricted: bool,
}

fn empty() -> State {
    State {
        prior: Prefix {
            illegal: false,
            exported: false,
            first: None,
        },
        closed: false,
        later: false,
        restricted: false,
    }
}

fn add(prior: Prefix, tag: Tag) -> Prefix {
    let first = if prior.first.is_some() {
        prior.first
    } else {
        Some(decorator(tag))
    };
    Prefix {
        illegal: prior.illegal || forbidden(tag),
        exported: prior.exported || export(tag),
        first,
    }
}

fn closed_at(was: bool, pos: usize, start: usize) -> bool {
    was || pos <= start
}

fn advance(pos: usize, st: State, info: &Header) -> State {
    let tag = info.tag;
    let closed = closed_at(st.closed, pos, info.span.start);
    State {
        prior: if closed { st.prior } else { add(st.prior, tag) },
        closed,
        later: st.later || (default_tag(tag) && pos < info.span.start),
        restricted: st.restricted || restricted(tag),
    }
}

fn summarize(file: &SourceFile, owner: Handle, pos: usize) -> State {
    let mut st = empty();
    let Some(slot) = locate(file, owner, 2) else {
        return st;
    };
    let mut i = 0;
    while let Some(h) = child(file, owner, slot, i) {
        let Some(info) = header(file, h) else {
            return st;
        };
        st = advance(pos, st, &info);
        i += 1;
    }
    st
}

fn method(tag: Tag) -> bool {
    matches!(tag, Tag::MethodDeclaration)
}

fn points_at_owner(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::GetAccessor
            | Tag::SetAccessor
            | Tag::MethodDeclaration
            | Tag::PropertyDeclaration
            | Tag::Parameter
    )
}

fn allowed(tag: Tag, outer: bool, body: bool, blocked: bool) -> bool {
    if class_like(tag) {
        return true;
    }
    if !outer {
        return false;
    }
    if matches!(tag, Tag::PropertyDeclaration) {
        return !blocked;
    }
    matches!(
        tag,
        Tag::GetAccessor | Tag::SetAccessor | Tag::MethodDeclaration
    ) && body
}

fn class_parent(file: &SourceFile, path: &Stack) -> bool {
    if let Some(outer) = parent(path, 1)
        && let Some(info) = header(file, outer)
    {
        return class_like(info.tag);
    }
    false
}

fn placement(
    src: &[u8],
    file: &SourceFile,
    span: Span,
    owner: &Header,
    body: bool,
) -> Option<Issue> {
    let pos = if points_at_owner(owner.tag) {
        owner.span.start
    } else {
        span.start
    };
    if let Some(range) = operand::token_at(src, file, pos) {
        if method(owner.tag) && !body {
            return Some(marks::emit_overload(range));
        }
        return Some(marks::emit_placement(range));
    }
    None
}

fn grouped(tag: Tag) -> bool {
    matches!(tag, Tag::ParenthesizedExpression)
}

fn expression(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(expr) = first(file, node, 10)
        && let Some(info) = header(file, expr)
        && !grouped(info.tag)
        && !name_chain::valid(file, expr, Mode::Decorator)
        && let Some(span) = operand::span(src, file, expr)
    {
        return Some(marks::emit_expression(span));
    }
    None
}

fn consistent(src: &[u8], file: &SourceFile, node: Handle, span: Span, st: State) -> Option<Issue> {
    if st.prior.illegal {
        return Some(marks::emit_placement(span));
    }
    if st.prior.exported {
        if matches!(st.prior.first, Some(true)) {
            return Some(marks::emit_export_sides(span));
        }
        if st.later {
            return Some(marks::emit_placement(span));
        }
    }
    expression(src, file, node)
}

pub(crate) fn check_decorator_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && decorator(info.tag)
        && let Some(h) = parent(path, 0)
        && let Some(owner) = header(file, h)
    {
        let st = summarize(file, h, info.span.start);
        let body = has(file, h, 21);
        if allowed(owner.tag, class_parent(file, path), body, st.restricted) {
            return consistent(src, file, node, info.span, st);
        }
        return placement(src, file, info.span, &owner, body);
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/decorator_tests.rs"]
mod tests;
