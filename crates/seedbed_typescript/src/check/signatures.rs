use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag};
use crate::parser::full::file_module::{Word, spells};
use crate::parser::full::roles::{first, read};

pub(super) fn parameters(tag: Tag) -> Option<usize> {
    if matches!(
        tag,
        Tag::FunctionType | Tag::CallSignature | Tag::ConstructSignature
    ) {
        Some(1)
    } else if matches!(
        tag,
        Tag::ConstructorType | Tag::Constructor | Tag::ArrowFunction
    ) {
        Some(2)
    } else if matches!(tag, Tag::GetAccessor | Tag::SetAccessor) {
        Some(3)
    } else if matches!(
        tag,
        Tag::FunctionDeclaration | Tag::FunctionExpression | Tag::MethodSignature
    ) {
        Some(4)
    } else if matches!(tag, Tag::MethodDeclaration) {
        Some(6)
    } else {
        None
    }
}

pub(super) fn signature(tag: Tag) -> bool {
    parameters(tag).is_some()
}

pub(super) fn parent(path: &Stack, distance: usize) -> Option<Handle> {
    if let Some(frame) = path.ancestor(distance) {
        return Some(frame.parent);
    }
    None
}

pub(super) fn has(file: &SourceFile, node: Handle, key: usize) -> bool {
    first(file, node, key).is_some()
}

pub(super) fn identifier_tag(tag: Tag) -> bool {
    matches!(tag, Tag::Identifier)
}

pub(super) fn identifier(src: &[u8], info: &Header, word: Word) -> bool {
    identifier_tag(info.tag) && spells(src, info.span, word)
}

pub(super) fn starts_receiver(src: &[u8], file: &SourceFile, node: Handle) -> bool {
    if let Some(key) = read(file, node, 4) {
        return identifier(src, &key, Word::This);
    }
    false
}

#[cfg(test)]
#[path = "../../tests/unit/check/signature_tests.rs"]
mod tests;
