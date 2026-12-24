use super::parameter_check::pattern;
use super::signatures::{has, identifier, parent, signature};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::file_module::Word;
use crate::parser::full::roles::read;

pub(super) mod marks;

fn property_modifier(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::PublicKeyword
            | Tag::PrivateKeyword
            | Tag::ProtectedKeyword
            | Tag::ReadonlyKeyword
            | Tag::OverrideKeyword
    )
}

fn declares(file: &SourceFile, node: Handle) -> bool {
    let mut i = 0;
    while let Some(modifier) = child(file, node, 0, i) {
        if let Some(info) = header(file, modifier)
            && property_modifier(info.tag)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn parameter(tag: Tag) -> bool {
    matches!(tag, Tag::Parameter)
}

fn constructor(tag: Tag) -> bool {
    matches!(tag, Tag::Constructor)
}

fn classify(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    built: bool,
) -> Option<Issue> {
    if let Some(key) = read(file, node, 4) {
        if pattern(key.tag) {
            return Some(marks::emit_pattern(info.span));
        }
        if has(file, node, 3) {
            return Some(marks::emit_rest(info.span));
        }
        if !built {
            return Some(marks::emit_owner(info.span));
        }
        if identifier(src, &key, Word::Constructor) {
            return Some(marks::emit_name(key.span));
        }
    }
    None
}

pub(crate) fn check_parameter_property(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && parameter(info.tag)
        && declares(file, node)
        && let Some(owner) = parent(path, 0)
        && let Some(outer) = header(file, owner)
        && signature(outer.tag)
    {
        let built = constructor(outer.tag) && has(file, owner, 21);
        return classify(src, file, node, &info, built);
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/property_tests.rs"]
mod tests;
