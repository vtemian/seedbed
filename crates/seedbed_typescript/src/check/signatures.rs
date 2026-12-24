use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::Tag;
use crate::parser::full::roles::first;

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

#[cfg(test)]
#[path = "signature_tests.rs"]
mod tests;
