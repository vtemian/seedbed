use super::signatures::parent;
use super::site;
use crate::parser::full::check_keys::{Spelling, spells};
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::{SourceFile, roles};
use crate::text::Span;

pub struct Hits {
    pub reserved: Option<Span>,
    pub outside: Option<Span>,
    pub misplaced: Option<Span>,
}

enum Place {
    Allowed,
    Outside,
    Misplaced,
}

pub(super) enum Site {
    Access,
    Loop,
    Operator,
    Other,
}

fn private(tag: Tag) -> bool {
    matches!(tag, Tag::PrivateIdentifier)
}

fn class(tag: Tag) -> bool {
    matches!(tag, Tag::ClassDeclaration | Tag::ClassExpression)
}

fn in_keyword(tag: Tag) -> bool {
    matches!(tag, Tag::InKeyword)
}

pub(super) fn site_of(tag: Tag) -> Site {
    if matches!(tag, Tag::PropertyAccessExpression) {
        return Site::Access;
    }
    if matches!(tag, Tag::ForInStatement) {
        return Site::Loop;
    }
    if matches!(tag, Tag::BinaryExpression) {
        return Site::Operator;
    }
    Site::Other
}

pub(super) fn inside_class(file: &SourceFile, path: &Stack) -> bool {
    let mut i = 0;
    while i < path.depth() {
        if let Some(owner) = parent(path, i)
            && let Some(info) = header(file, owner)
            && class(info.tag)
        {
            return true;
        }
        i += 1;
    }
    false
}

pub(super) fn membership(file: &SourceFile, node: Handle, left: bool) -> bool {
    if left && let Some(op) = roles::read(file, node, 101) {
        return in_keyword(op.tag);
    }
    false
}

fn within(file: &SourceFile, owner: Handle, site: &Site, key: bool, left: bool) -> Place {
    if key {
        return Place::Allowed;
    }
    match site {
        Site::Loop => Place::Allowed,
        Site::Operator => {
            if membership(file, owner, left) {
                Place::Allowed
            } else {
                Place::Misplaced
            }
        }
        Site::Access | Site::Other => Place::Misplaced,
    }
}

fn place(file: &SourceFile, path: &Stack) -> Place {
    if let Some(frame) = path.ancestor(0)
        && let Some(info) = header(file, frame.parent)
    {
        let site = site_of(info.tag);
        let key = site::role(frame.role, 4);
        if key && !matches!(site, Site::Access) {
            return Place::Allowed;
        }
        if !inside_class(file, path) {
            return Place::Outside;
        }
        let left = site::role(frame.role, 72);
        return within(file, frame.parent, &site, key, left);
    }
    Place::Allowed
}

fn reserved(src: &[u8], span: Span) -> Option<Span> {
    if spells(src, span, Spelling::Private, b"constructor") {
        return Some(span);
    }
    None
}

fn empty() -> Hits {
    Hits {
        reserved: None,
        outside: None,
        misplaced: None,
    }
}

fn located(reserved: Option<Span>, place: &Place, span: Span) -> Hits {
    match place {
        Place::Allowed => Hits {
            reserved,
            outside: None,
            misplaced: None,
        },
        Place::Outside => Hits {
            reserved,
            outside: Some(span),
            misplaced: None,
        },
        Place::Misplaced => Hits {
            reserved,
            outside: None,
            misplaced: Some(span),
        },
    }
}

pub(crate) fn check_private_check(
    src: &[u8],
    file: &SourceFile,
    _node: Handle,
    info: &Header,
    path: &Stack,
) -> Hits {
    if private(info.tag) {
        let name = reserved(src, info.span);
        let place = place(file, path);
        return located(name, &place, info.span);
    }
    empty()
}

#[cfg(test)]
#[path = "../../tests/unit/check/private_tests.rs"]
mod tests;
