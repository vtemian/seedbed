use super::{Members, class, classify, entry, private};
use crate::check::private_check::{Site, membership, site_of};
use crate::check::site::role;
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Key, Spelling, equal, read};
use crate::parser::full::check_stack::{Frame, Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::roles;
use crate::text::Span;

fn body(file: &SourceFile, frame: Frame) -> bool {
    if role(frame.role, 8)
        && let Some(info) = header(file, frame.parent)
    {
        return class(info.tag);
    }
    false
}

fn declares(src: &[u8], file: &SourceFile, member: Handle, key: Key) -> bool {
    if let Some(item) = entry(src, file, member) {
        return equal(src, item.key, key);
    }
    false
}

fn members(src: &[u8], file: &SourceFile, group: Members, key: Key) -> bool {
    let mut i = 0;
    while let Some(member) = child(file, group.owner, group.slot, i) {
        if declares(src, file, member, key) {
            return true;
        }
        i += 1;
    }
    false
}

fn exposes(src: &[u8], file: &SourceFile, frame: Frame, key: Key) -> bool {
    let owner = frame.parent;
    if body(file, frame)
        && let Some(slot) = roles::locate(file, owner, 8)
    {
        return members(src, file, Members { owner, slot }, key);
    }
    false
}

fn declared(src: &[u8], file: &SourceFile, path: &Stack, key: Key) -> bool {
    let mut i = 0;
    while i < path.depth() {
        if let Some(frame) = path.ancestor(i)
            && exposes(src, file, frame, key)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn declaration(file: &SourceFile, frame: Frame, tag: Tag, path: &Stack) -> bool {
    if role(frame.role, 4)
        && classify(tag).is_some()
        && let Some(outer) = path.ancestor(1)
    {
        return body(file, outer);
    }
    false
}

fn super_base(file: &SourceFile, owner: Handle) -> bool {
    if let Some(base) = roles::read(file, owner, 10) {
        return matches!(base.tag, Tag::SuperKeyword);
    }
    false
}

fn reference(file: &SourceFile, frame: Frame, tag: Tag) -> bool {
    match site_of(tag) {
        Site::Access => role(frame.role, 4) && !super_base(file, frame.parent),
        Site::Operator => membership(file, frame.parent, role(frame.role, 72)),
        Site::Loop | Site::Other => false,
    }
}

fn valid(src: &[u8], file: &SourceFile, path: &Stack, span: Span) -> bool {
    let Some(frame) = path.ancestor(0) else {
        return false;
    };
    let Some(info) = header(file, frame.parent) else {
        return false;
    };
    if declaration(file, frame, info.tag, path) {
        return true;
    }
    if reference(file, frame, info.tag)
        && let Some(key) = read(src, span, Spelling::Private)
    {
        return declared(src, file, path, key);
    }
    false
}

pub(crate) fn violation(
    src: &[u8],
    file: &SourceFile,
    info: &Header,
    path: &Stack,
) -> Option<Span> {
    if private(info.tag) && !valid(src, file, path, info.span) {
        return Some(info.span);
    }
    None
}
