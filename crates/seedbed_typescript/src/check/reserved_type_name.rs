use super::signatures::identifier_tag;
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Key, Spelling, read, word};
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::roles;

pub(super) mod marks;

const ANY: [u8; 3] = [97, 110, 121];
const UNKNOWN: [u8; 7] = [117, 110, 107, 110, 111, 119, 110];
const NEVER: [u8; 5] = [110, 101, 118, 101, 114];
const NUMBER: [u8; 6] = [110, 117, 109, 98, 101, 114];
const BIGINT: [u8; 6] = [98, 105, 103, 105, 110, 116];
const BOOLEAN: [u8; 7] = [98, 111, 111, 108, 101, 97, 110];
const STRING: [u8; 6] = [115, 116, 114, 105, 110, 103];
const SYMBOL: [u8; 6] = [115, 121, 109, 98, 111, 108];
const VOID: [u8; 4] = [118, 111, 105, 100];
const OBJECT: [u8; 6] = [111, 98, 106, 101, 99, 116];
const UNDEFINED: [u8; 9] = [117, 110, 100, 101, 102, 105, 110, 101, 100];

pub(super) fn decoded(src: &[u8], info: &Header) -> Option<Key> {
    if identifier_tag(info.tag) {
        return read(src, info.span, Spelling::Scalar);
    }
    None
}

pub(super) fn reserved(src: &[u8], value: Option<Key>) -> bool {
    let Some(key) = value else {
        return false;
    };
    word(src, key, &ANY)
        || word(src, key, &UNKNOWN)
        || word(src, key, &NEVER)
        || word(src, key, &NUMBER)
        || word(src, key, &BIGINT)
        || word(src, key, &BOOLEAN)
        || word(src, key, &STRING)
        || word(src, key, &SYMBOL)
        || word(src, key, &VOID)
        || word(src, key, &OBJECT)
        || word(src, key, &UNDEFINED)
}

enum Target {
    Class,
    Enum,
    Interface,
    Alias,
}

fn target(tag: Tag) -> Option<Target> {
    if matches!(tag, Tag::ClassDeclaration | Tag::ClassExpression) {
        return Some(Target::Class);
    }
    if matches!(tag, Tag::EnumDeclaration) {
        return Some(Target::Enum);
    }
    if matches!(tag, Tag::InterfaceDeclaration) {
        return Some(Target::Interface);
    }
    if matches!(tag, Tag::TypeAliasDeclaration) {
        return Some(Target::Alias);
    }
    None
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub(crate) fn check_reserved_type_name(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    _path: &Stack,
) -> Option<Issue> {
    let Some(info) = header(file, node) else {
        return None;
    };
    let Some(owner) = target(info.tag) else {
        return None;
    };
    let Some(key) = roles::read(file, node, 4) else {
        return None;
    };
    if !reserved(src, decoded(src, &key)) {
        return None;
    }
    Some(match owner {
        Target::Class => marks::emit_class(key.span),
        Target::Enum => marks::emit_enum(key.span),
        Target::Interface => marks::emit_interface(key.span),
        Target::Alias => marks::emit_alias(key.span),
    })
}
