use super::{Fault, illegal};
use crate::check::{accessor_check, signatures, site};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Tag, child, header};
use crate::token::TokenKind;

#[derive(Clone, Copy)]
pub(super) struct Query {
    pub(super) call: bool,
    pub(super) computed: bool,
    pub(super) member: Handle,
    pub(super) tag: Tag,
}

fn static_tag(tag: Tag) -> bool {
    matches!(tag, Tag::StaticKeyword)
}

fn marked_static(file: &SourceFile, member: Handle) -> bool {
    let mut i = 0;
    while let Some(modifier) = child(file, member, 0, i) {
        if let Some(info) = header(file, modifier)
            && static_tag(info.tag)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn ctor(tag: Tag) -> bool {
    matches!(tag, Tag::Constructor)
}

fn admissible(file: &SourceFile, query: Query) -> bool {
    if query.call {
        return ctor(query.tag);
    }
    !ctor(query.tag) || !marked_static(file, query.member)
}

fn heritage(tag: Tag) -> bool {
    matches!(tag, Tag::HeritageClause)
}

fn extends_word(token: Option<TokenKind>) -> bool {
    matches!(token, Some(TokenKind::KwExtends))
}

fn is_extends(file: &SourceFile, node: Handle) -> bool {
    if let Some(info) = header(file, node)
        && heritage(info.tag)
    {
        return extends_word(site::token(file, node));
    }
    false
}

fn inherits(file: &SourceFile, owner: Handle) -> bool {
    let mut i = 0;
    while let Some(clause) = child(file, owner, 3, i) {
        if is_extends(file, clause) {
            return signatures::has(file, clause, 69);
        }
        i += 1;
    }
    false
}

fn object(tag: Tag) -> bool {
    matches!(tag, Tag::ObjectLiteralExpression)
}

pub(super) fn resolve(file: &SourceFile, stack: &Stack, i: usize, query: Query) -> Option<Fault> {
    let invalid = Some(illegal(query.call, query.computed));
    if let Some(owner) = stack.ancestor(i)
        && let Some(info) = header(file, owner.parent)
        && admissible(file, query)
    {
        if object(info.tag) {
            return None;
        }
        if !accessor_check::class_like(info.tag) {
            return invalid;
        }
        if inherits(file, owner.parent) {
            return None;
        }
        return Some(Fault::Base);
    }
    invalid
}
