use super::property_key::{PropertyKey, fingerprint, property_key, same_key};
use super::signatures::parent;
use super::site::role;
use super::write::path::assigned;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Tag, child, header};
use crate::parser::full::roles::{first, locate, read};
use crate::text::Span;
use alloc::vec::Vec;

pub(super) mod marks;

pub struct Hits {
    pub cover: Option<Span>,
    pub problem: Option<Issue>,
    pub optional: Option<Span>,
    pub definite: Option<Span>,
    pub private_name: Option<Span>,
    pub bigint_name: Option<Span>,
    pub computed_comma: Option<Span>,
}

#[derive(Clone, Copy)]
enum Sort {
    Data,
    Method,
    Getter,
    Setter,
    Other,
}

enum Clash {
    Data,
    Method,
    Accessor,
    Conflict,
}

struct Entry {
    key: PropertyKey,
    print: u64,
    sort: Sort,
}

struct Prior {
    latest: Option<Sort>,
    getter: bool,
    setter: bool,
}

fn shorthand(tag: Tag) -> bool {
    matches!(tag, Tag::ShorthandPropertyAssignment)
}

fn data(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::PropertyAssignment | Tag::ShorthandPropertyAssignment
    )
}

fn object(tag: Tag) -> bool {
    matches!(tag, Tag::ObjectLiteralExpression)
}

fn sort(tag: Tag) -> Sort {
    if data(tag) {
        return Sort::Data;
    }
    if matches!(tag, Tag::MethodDeclaration) {
        return Sort::Method;
    }
    if matches!(tag, Tag::GetAccessor) {
        return Sort::Getter;
    }
    if matches!(tag, Tag::SetAccessor) {
        return Sort::Setter;
    }
    Sort::Other
}

fn accessor(seen: bool) -> Option<Clash> {
    if seen {
        return Some(Clash::Accessor);
    }
    None
}

fn paired(latest: Sort) -> bool {
    match latest {
        Sort::Getter | Sort::Setter => true,
        Sort::Data | Sort::Method | Sort::Other => false,
    }
}

fn clash(latest: Sort, next: Sort, prior: &Prior) -> Option<Clash> {
    match next {
        Sort::Data if matches!(latest, Sort::Data) => Some(Clash::Data),
        Sort::Method if matches!(latest, Sort::Method) => Some(Clash::Method),
        Sort::Getter if paired(latest) => accessor(prior.getter),
        Sort::Setter if paired(latest) => accessor(prior.setter),
        Sort::Data | Sort::Method | Sort::Getter | Sort::Setter | Sort::Other => {
            Some(Clash::Conflict)
        }
    }
}

fn collision(next: Sort, prior: &Prior) -> Option<Clash> {
    if let Some(latest) = prior.latest {
        return clash(latest, next, prior);
    }
    None
}

fn noted(prior: Prior, sort: Sort) -> Prior {
    let mut prior = prior;
    match sort {
        Sort::Getter => prior.getter = true,
        Sort::Setter => prior.setter = true,
        Sort::Data | Sort::Method | Sort::Other => {}
    }
    prior.latest = Some(sort);
    prior
}

fn compared(src: &[u8], prior: Prior, entry: &Entry, next: &Entry) -> Prior {
    if entry.print == next.print && same_key(src, &entry.key, &next.key) {
        return noted(prior, entry.sort);
    }
    prior
}

fn earlier(src: &[u8], seen: &[Entry], next: &Entry) -> Prior {
    let mut prior = Prior {
        latest: None,
        getter: false,
        setter: false,
    };
    let mut i = 0;
    while i < seen.len() {
        prior = compared(src, prior, &seen[i], next);
        i += 1;
    }
    prior
}

fn report(clash: &Clash, span: Span) -> Issue {
    match clash {
        Clash::Data => marks::emit_duplicate_data(span),
        Clash::Method => marks::emit_duplicate_method(span),
        Clash::Accessor => marks::emit_duplicate_accessor(span),
        Clash::Conflict => marks::emit_conflict(span),
    }
}

fn entry(src: &[u8], file: &SourceFile, property: Handle) -> Option<(Entry, Span)> {
    if let Some(info) = header(file, property)
        && let Some(name) = first(file, property, 4)
        && let Some(label) = header(file, name)
        && let Some(key) = property_key(src, file, name, &label)
    {
        let print = fingerprint(src, &key);
        let entry = Entry {
            key,
            print,
            sort: sort(info.tag),
        };
        return Some((entry, label.span));
    }
    None
}

fn duplicate(src: &[u8], file: &SourceFile, node: Handle, slot: usize) -> Option<Issue> {
    let mut seen = Vec::new();
    let mut i = 0;
    while let Some(property) = child(file, node, slot, i) {
        if let Some((next, span)) = entry(src, file, property) {
            if let Some(found) = collision(next.sort, &earlier(src, &seen, &next)) {
                return Some(report(&found, span));
            }
            seen.push(next);
        }
        i += 1;
    }
    None
}

fn key_owner(file: &SourceFile, path: &Stack) -> Option<Tag> {
    if let Some(frame) = path.ancestor(0)
        && role(frame.role, 4)
        && let Some(outer) = parent(path, 1)
        && let Some(container) = header(file, outer)
        && object(container.tag)
        && let Some(info) = header(file, frame.parent)
    {
        return Some(info.tag);
    }
    None
}

fn private_name(file: &SourceFile, node: Handle, path: &Stack) -> Option<Span> {
    if let Some(info) = header(file, node)
        && matches!(info.tag, Tag::PrivateIdentifier)
        && key_owner(file, path).is_some()
    {
        return Some(info.span);
    }
    None
}

fn bigint_name(file: &SourceFile, node: Handle, path: &Stack) -> Option<Span> {
    if let Some(info) = header(file, node)
        && matches!(info.tag, Tag::BigIntLiteral)
        && let Some(owner) = key_owner(file, path)
        && data(owner)
    {
        return Some(info.span);
    }
    None
}

fn named(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::PropertyAssignment
            | Tag::ShorthandPropertyAssignment
            | Tag::GetAccessor
            | Tag::SetAccessor
            | Tag::MethodDeclaration
            | Tag::MethodSignature
            | Tag::PropertyDeclaration
            | Tag::PropertySignature
    )
}

fn comma(tag: Tag) -> bool {
    matches!(tag, Tag::CommaToken)
}

fn computed_comma(file: &SourceFile, node: Handle, path: &Stack) -> Option<Span> {
    if let Some(info) = header(file, node)
        && matches!(info.tag, Tag::ComputedPropertyName)
        && let Some(owner) = parent(path, 0)
        && let Some(outer) = header(file, owner)
        && named(outer.tag)
        && let Some(value) = first(file, node, 10)
        && let Some(operator) = read(file, value, 101)
        && comma(operator.tag)
        && let Some(expression) = header(file, value)
    {
        return Some(expression.span);
    }
    None
}

pub(crate) fn check_object_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && object(info.tag)
        && let Some(slot) = locate(file, node, 96)
        && !assigned(file, path, 0)
    {
        return duplicate(src, file, node, slot);
    }
    None
}

fn cover(file: &SourceFile, node: Handle, path: &Stack) -> Option<Span> {
    if let Some(info) = header(file, node)
        && shorthand(info.tag)
        && let Some(mark) = read(file, node, 25)
        && let Some(owner) = parent(path, 0)
        && let Some(outer) = header(file, owner)
        && object(outer.tag)
        && !assigned(file, path, 1)
    {
        return Some(mark.span);
    }
    None
}

fn marker(file: &SourceFile, node: Handle, key: usize) -> Option<Span> {
    if let Some(info) = header(file, node)
        && data(info.tag)
        && let Some(mark) = read(file, node, key)
    {
        return Some(mark.span);
    }
    None
}

pub(crate) fn check_objects(src: &[u8], file: &SourceFile, node: Handle, path: &Stack) -> Hits {
    Hits {
        cover: cover(file, node, path),
        problem: check_object_check(src, file, node, path),
        optional: marker(file, node, 5),
        definite: marker(file, node, 24),
        private_name: private_name(file, node, path),
        bigint_name: bigint_name(file, node, path),
        computed_comma: computed_comma(file, node, path),
    }
}
