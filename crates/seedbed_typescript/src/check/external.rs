use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{Tag, header};
use crate::parser::full::roles::first;

fn alias(tag: Tag) -> bool {
    matches!(tag, Tag::ImportEqualsDeclaration)
}

fn reference(tag: Tag) -> bool {
    matches!(tag, Tag::ExternalModuleReference)
}

fn declaration(tag: Tag) -> bool {
    matches!(tag, Tag::ImportDeclaration | Tag::ExportDeclaration)
}

fn required(file: &SourceFile, node: Handle) -> Option<Handle> {
    if let Some(target) = first(file, node, 54)
        && let Some(info) = header(file, target)
        && reference(info.tag)
    {
        return first(file, target, 10);
    }
    None
}

pub(super) fn specifier(file: &SourceFile, node: Handle, tag: Tag) -> Option<Handle> {
    if alias(tag) {
        return required(file, node);
    }
    if declaration(tag) {
        return first(file, node, 51);
    }
    None
}
