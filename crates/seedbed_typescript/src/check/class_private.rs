use super::modifiers::collect;
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Key, Spelling, equal, read as spelled};
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::roles::{locate, read};
use crate::text::Span;

pub(super) mod marks;
pub(crate) mod scope;

#[derive(Clone, Copy)]
enum Sort {
    Method,
    Getter,
    Setter,
    Field,
}

fn classify(tag: Tag) -> Option<Sort> {
    if matches!(tag, Tag::PropertyDeclaration) {
        return Some(Sort::Field);
    }
    if matches!(tag, Tag::MethodDeclaration) {
        return Some(Sort::Method);
    }
    if matches!(tag, Tag::GetAccessor) {
        return Some(Sort::Getter);
    }
    if matches!(tag, Tag::SetAccessor) {
        return Some(Sort::Setter);
    }
    None
}

fn compatible(a: Sort, b: Sort) -> bool {
    match a {
        Sort::Method => matches!(b, Sort::Method),
        Sort::Getter => matches!(b, Sort::Setter),
        Sort::Setter => matches!(b, Sort::Getter),
        Sort::Field => false,
    }
}

struct Entry {
    key: Key,
    span: Span,
    fixed: bool,
    sort: Sort,
}

fn private(tag: Tag) -> bool {
    matches!(tag, Tag::PrivateIdentifier)
}

fn class(tag: Tag) -> bool {
    matches!(tag, Tag::ClassDeclaration | Tag::ClassExpression)
}

fn entry(src: &[u8], file: &SourceFile, member: Handle) -> Option<Entry> {
    if let Some(info) = header(file, member)
        && let Some(sort) = classify(info.tag)
        && let Some(name) = read(file, member, 4)
        && private(name.tag)
        && let Some(key) = spelled(src, name.span, Spelling::Private)
    {
        return Some(Entry {
            key,
            span: name.span,
            fixed: collect(file, member).in_static.is_some(),
            sort,
        });
    }
    None
}

fn conflict(src: &[u8], prior: &Entry, next: &Entry) -> bool {
    equal(src, prior.key, next.key)
        && (prior.fixed != next.fixed || !compatible(prior.sort, next.sort))
}

#[derive(Clone, Copy)]
struct Members {
    owner: Handle,
    slot: usize,
}

fn earlier(
    src: &[u8],
    file: &SourceFile,
    all: Members,
    mut i: usize,
    next: &Entry,
) -> Option<bool> {
    while i > 0 {
        i -= 1;
        if let Some(member) = child(file, all.owner, all.slot, i)
            && let Some(prior) = entry(src, file, member)
            && conflict(src, &prior, next)
        {
            return Some(prior.fixed != next.fixed);
        }
    }
    None
}

fn report(crossed: bool, span: Span) -> Issue {
    if crossed {
        return marks::emit_static_instance(span);
    }
    marks::emit_duplicate(span)
}

fn first_conflict(src: &[u8], file: &SourceFile, all: Members) -> Option<Issue> {
    let mut i = 0;
    while let Some(member) = child(file, all.owner, all.slot, i) {
        if let Some(next) = entry(src, file, member)
            && let Some(crossed) = earlier(src, file, all, i, &next)
        {
            return Some(report(crossed, next.span));
        }
        i += 1;
    }
    None
}

pub(crate) fn check_class_private(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    _path: &Stack,
) -> Option<Issue> {
    if class(info.tag)
        && let Some(slot) = locate(file, node, 8)
    {
        let all = Members { owner: node, slot };
        return first_conflict(src, file, all);
    }
    None
}
