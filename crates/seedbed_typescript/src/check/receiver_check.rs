use super::signatures::{identifier, parent, signature};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Tag, header};
use crate::parser::full::file_module::Word;
use crate::parser::full::roles::read;
use crate::text::Span;

pub(super) mod marks;

fn restricted(tag: Tag, span: Span) -> Option<Issue> {
    if matches!(
        tag,
        Tag::Constructor | Tag::ConstructSignature | Tag::ConstructorType
    ) {
        return Some(marks::emit_constructor(span));
    }
    if matches!(tag, Tag::ArrowFunction) {
        return Some(marks::emit_arrow(span));
    }
    if matches!(tag, Tag::GetAccessor | Tag::SetAccessor) {
        return Some(marks::emit_accessor(span));
    }
    None
}

pub(super) fn placed(a: Span, b: Span) -> bool {
    a.start == b.start && a.stop == b.stop
}

fn owner_issue(file: &SourceFile, path: &Stack, span: Span) -> Option<Issue> {
    if let Some(owner) = parent(path, 0)
        && let Some(info) = header(file, owner)
        && signature(info.tag)
        && let Some(first) = read(file, owner, 20)
    {
        if placed(first.span, span) {
            return restricted(info.tag, span);
        }
        return Some(marks::emit_placement(span));
    }
    None
}

fn parameter(tag: Tag) -> bool {
    matches!(tag, Tag::Parameter)
}

pub(crate) fn check_receiver_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && parameter(info.tag)
        && let Some(key) = read(file, node, 4)
        && (identifier(src, &key, Word::This) || identifier(src, &key, Word::New))
    {
        return owner_issue(file, path, info.span);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{Span, placed};

    #[test]
    fn placement_checks_both_ends() {
        let span = Span { start: 5, stop: 15 };
        assert!(placed(span, span));
        assert!(!placed(span, Span { start: 6, ..span }));
        assert!(!placed(span, Span { stop: 14, ..span }));
    }
}
