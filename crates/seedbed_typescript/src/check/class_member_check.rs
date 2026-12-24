use super::accessor_check::class_like;
use super::modifiers::{Seen, collect};
use super::property_key::{MemberKey, member_key, public_word, same_member};
use super::signatures::parent;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Tag, child, header};
use crate::parser::full::roles::{locate, read};
use crate::text::Span;

pub(super) mod marks;

#[derive(Clone, Copy)]
enum Sort {
    Getter,
    Setter,
    Plain,
}

fn sort(tag: Tag) -> Option<Sort> {
    if matches!(tag, Tag::GetAccessor) {
        return Some(Sort::Getter);
    }
    if matches!(tag, Tag::SetAccessor) {
        return Some(Sort::Setter);
    }
    if matches!(tag, Tag::MethodDeclaration | Tag::PropertyDeclaration) {
        return Some(Sort::Plain);
    }
    None
}

fn opposite(a: Sort, b: Option<Sort>) -> bool {
    match a {
        Sort::Getter => matches!(b, Some(Sort::Setter)),
        Sort::Setter => matches!(b, Some(Sort::Getter)),
        Sort::Plain => false,
    }
}

pub(super) fn level(seen: &Seen) -> usize {
    if seen.private {
        0
    } else if seen.protected {
        1
    } else {
        2
    }
}

struct Member {
    key: MemberKey,
    sort: Sort,
    seen: Seen,
}

fn partner(src: &[u8], file: &SourceFile, other: Handle, member: &Member) -> Option<Seen> {
    if let Some(info) = header(file, other)
        && opposite(member.sort, sort(info.tag))
    {
        let seen = collect(file, other);
        if seen.in_static.is_some() == member.seen.in_static.is_some()
            && let Some(key) = member_key(src, file, other)
            && same_member(src, &key, &member.key)
        {
            return Some(seen);
        }
    }
    None
}

fn search(
    src: &[u8],
    file: &SourceFile,
    owner: Handle,
    slot: usize,
    member: &Member,
) -> Option<Seen> {
    let mut i = 0;
    while let Some(other) = child(file, owner, slot, i) {
        if let Some(seen) = partner(src, file, other, member) {
            return Some(seen);
        }
        i += 1;
    }
    None
}

fn find(src: &[u8], file: &SourceFile, owner: Handle, member: &Member) -> Option<Seen> {
    if let Some(slot) = locate(file, owner, 8) {
        return search(src, file, owner, slot, member);
    }
    None
}

fn hidden(sort: Sort, own: usize, other: usize) -> bool {
    match sort {
        Sort::Getter => own < other,
        Sort::Setter | Sort::Plain => other < own,
    }
}

fn pair(member: &Member, other: &Seen, span: Span) -> Option<Issue> {
    if member.seen.is_abstract != other.is_abstract {
        return Some(marks::emit_accessor_abstract(span));
    }
    if hidden(member.sort, level(&member.seen), level(other)) {
        return Some(marks::emit_accessor_visibility(span));
    }
    None
}

pub(crate) fn check_class_member_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && let Some(sort) = sort(info.tag)
        && let Some(owner) = parent(path, 0)
        && let Some(outer) = header(file, owner)
        && class_like(outer.tag)
        && let Some(key) = member_key(src, file, node)
        && let Some(name) = read(file, node, 4)
    {
        let member = Member {
            key,
            sort,
            seen: collect(file, node),
        };
        if !outer.flags.ambient
            && member.seen.in_static.is_some()
            && public_word(src, &member.key, b"prototype")
        {
            return Some(marks::emit_prototype(name.span));
        }
        if let Some(other) = find(src, file, owner, &member) {
            return pair(&member, &other, name.span);
        }
    }
    None
}
