use super::number_key::number_key;
use super::site::token;
use crate::parser::full::SourceFile;
use crate::parser::full::check_key_view::{Direct, direct};
use crate::parser::full::check_keys::{Key, bytes, matching, take, word};
use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::roles::first;
use crate::token::TokenKind;
use alloc::vec::Vec;

const MODULUS: u64 = 4_294_967_291;

pub(super) enum PropertyKey {
    Text(Key),
    Number(Vec<u8>),
}

pub(super) struct MemberKey {
    private: bool,
    key: PropertyKey,
}

fn text(key: Option<Key>) -> Option<PropertyKey> {
    if let Some(key) = key {
        return Some(PropertyKey::Text(key));
    }
    None
}

fn number(src: &[u8], info: &Header, negative: bool) -> Option<PropertyKey> {
    if let Some(name) = number_key(src, info.span, negative) {
        return Some(PropertyKey::Number(name));
    }
    None
}

fn prefix(tag: Tag) -> bool {
    matches!(tag, Tag::PrefixUnaryExpression)
}

fn identifier(tag: Tag) -> bool {
    matches!(tag, Tag::Identifier)
}

fn numeric(tag: Tag) -> bool {
    matches!(tag, Tag::NumericLiteral)
}

fn sign(operator: Option<TokenKind>) -> Option<bool> {
    match operator {
        Some(TokenKind::Minus) => Some(true),
        Some(TokenKind::Plus) => Some(false),
        _ => None,
    }
}

fn signed(src: &[u8], file: &SourceFile, node: Handle) -> Option<PropertyKey> {
    if let Some(negative) = sign(token(file, node))
        && let Some(operand) = first(file, node, 107)
        && let Some(info) = header(file, operand)
        && numeric(info.tag)
    {
        return number(src, &info, negative);
    }
    None
}

fn literal(src: &[u8], info: &Header) -> Option<PropertyKey> {
    if identifier(info.tag) {
        return None;
    }
    match direct(src, info) {
        Direct::Public(key) => text(key),
        Direct::Numeric => number(src, info, false),
        Direct::Private(_) | Direct::Computed => None,
    }
}

fn computed(src: &[u8], file: &SourceFile, name: Handle) -> Option<PropertyKey> {
    if let Some(value) = first(file, name, 10)
        && let Some(info) = header(file, value)
    {
        if prefix(info.tag) {
            return signed(src, file, value);
        }
        return literal(src, &info);
    }
    None
}

pub(super) fn property_key(
    src: &[u8],
    file: &SourceFile,
    name: Handle,
    info: &Header,
) -> Option<PropertyKey> {
    match direct(src, info) {
        Direct::Public(key) => text(key),
        Direct::Numeric => number(src, info, false),
        Direct::Computed => computed(src, file, name),
        Direct::Private(_) => None,
    }
}

fn wrapped(private: bool, key: Option<PropertyKey>) -> Option<MemberKey> {
    if let Some(key) = key {
        return Some(MemberKey { private, key });
    }
    None
}

pub(super) fn member_key(src: &[u8], file: &SourceFile, member: Handle) -> Option<MemberKey> {
    if let Some(name) = first(file, member, 4)
        && let Some(info) = header(file, name)
    {
        if let Direct::Private(key) = direct(src, &info) {
            return wrapped(true, text(key));
        }
        return wrapped(false, property_key(src, file, name, &info));
    }
    None
}

pub(super) fn same_key(src: &[u8], a: &PropertyKey, b: &PropertyKey) -> bool {
    match a {
        PropertyKey::Text(left) => match b {
            PropertyKey::Text(right) => matching(src, *left, src, *right),
            PropertyKey::Number(right) => word(src, *left, right),
        },
        PropertyKey::Number(left) => match b {
            PropertyKey::Text(right) => word(src, *right, left),
            PropertyKey::Number(right) => matching(left, bytes(left), right, bytes(right)),
        },
    }
}

pub(super) fn same_member(src: &[u8], a: &MemberKey, b: &MemberKey) -> bool {
    a.private == b.private && same_key(src, &a.key, &b.key)
}

pub(super) fn public_word(src: &[u8], member: &MemberKey, expected: &[u8]) -> bool {
    if member.private {
        return false;
    }
    match &member.key {
        PropertyKey::Text(key) => word(src, *key, expected),
        PropertyKey::Number(name) => word(name, bytes(name), expected),
    }
}

fn folded(src: &[u8], key: Key) -> u64 {
    let mut state = 0;
    let mut rest = key;
    while let Some((unit, next)) = take(src, rest) {
        state = (state * 31 + u64::from(unit)) % MODULUS;
        rest = next;
    }
    state
}

pub(super) fn member_print(src: &[u8], member: &MemberKey) -> u64 {
    fingerprint(src, &member.key) + 1
}

pub(super) fn fingerprint(src: &[u8], key: &PropertyKey) -> u64 {
    match key {
        PropertyKey::Text(key) => folded(src, *key),
        PropertyKey::Number(name) => folded(name, bytes(name)),
    }
}
