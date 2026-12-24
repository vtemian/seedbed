use super::operand::token_at;
use super::signatures::parent;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, header, items};
use crate::parser::full::roles::{first, read};
use crate::text::Span;

pub(super) mod marks;

enum Target {
    Mapped,
    Property,
    Infer,
    Other,
}

fn target(tag: Tag) -> Target {
    if matches!(tag, Tag::MappedType) {
        return Target::Mapped;
    }
    if matches!(tag, Tag::PropertyDeclaration | Tag::PropertySignature) {
        return Target::Property;
    }
    if matches!(tag, Tag::InferType) {
        return Target::Infer;
    }
    Target::Other
}

fn named(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::PropertyDeclaration
            | Tag::PropertySignature
            | Tag::MethodDeclaration
            | Tag::GetAccessor
            | Tag::SetAccessor
    )
}

fn constructor_tag(tag: Tag) -> bool {
    matches!(tag, Tag::Constructor)
}

fn member(src: &[u8], file: &SourceFile, node: Handle, info: &Header) -> Option<Span> {
    if named(info.tag) {
        if let Some(key) = read(file, node, 4) {
            return Some(key.span);
        }
        return None;
    }
    if constructor_tag(info.tag) {
        let start = info.span.start;
        let pos = if let Some(mods) = items(file, node, 0) {
            mods.span.stop
        } else {
            start
        };
        if let Some(mark) = token_at(src, file, pos) {
            return Some(Span {
                start,
                stop: mark.stop,
            });
        }
        return None;
    }
    Some(info.span)
}

fn report(src: &[u8], file: &SourceFile, owner: Handle, mapped: bool) -> Option<Issue> {
    if let Some(node) = first(file, owner, 8)
        && let Some(info) = header(file, node)
        && let Some(span) = member(src, file, node, &info)
    {
        if mapped {
            return Some(marks::emit_mapped_member(span));
        }
        return Some(marks::emit_mapped_property(span));
    }
    None
}

fn computed(tag: Tag) -> bool {
    matches!(tag, Tag::ComputedPropertyName)
}

fn in_keyword(tag: Tag) -> bool {
    matches!(tag, Tag::InKeyword)
}

pub(super) fn mapped_name(file: &SourceFile, node: Handle) -> bool {
    if let Some(info) = header(file, node)
        && computed(info.tag)
        && let Some(expr) = first(file, node, 10)
        && let Some(op) = read(file, expr, 101)
    {
        return in_keyword(op.tag);
    }
    false
}

fn mapped(tag: Tag) -> bool {
    matches!(tag, Tag::MappedType)
}

fn property(src: &[u8], file: &SourceFile, node: Handle, path: &Stack) -> Option<Issue> {
    if let Some(key) = first(file, node, 4)
        && mapped_name(file, key)
        && let Some(owner) = parent(path, 0)
        && let Some(info) = header(file, owner)
        && !mapped(info.tag)
    {
        return report(src, file, owner, false);
    }
    None
}

fn conditional(tag: Tag) -> bool {
    matches!(tag, Tag::ConditionalType)
}

fn permits(file: &SourceFile, path: &Stack) -> bool {
    let mut i = 0;
    while i < path.depth() {
        if let Some(frame) = path.ancestor(i)
            && frame.role.0 == 79
            && let Some(info) = header(file, frame.parent)
            && conditional(info.tag)
        {
            return true;
        }
        i += 1;
    }
    false
}

pub(crate) fn check_type_context(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        match target(info.tag) {
            Target::Mapped => return report(src, file, node, true),
            Target::Property => return property(src, file, node, path),
            Target::Infer => {
                if !permits(file, path) {
                    return Some(marks::emit_infer(info.span));
                }
            }
            Target::Other => {}
        }
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/type_context_tests.rs"]
mod tests;
