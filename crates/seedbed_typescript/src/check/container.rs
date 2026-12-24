use crate::check::{flow, jump};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::Stack;
use crate::parser::full::check_view::{Tag, header};

fn scoped(tag: Tag) -> bool {
    flow::is_boundary(tag)
        || matches!(
            tag,
            Tag::ModuleDeclaration
                | Tag::PropertyDeclaration
                | Tag::PropertySignature
                | Tag::MethodSignature
                | Tag::CallSignature
                | Tag::ConstructSignature
                | Tag::IndexSignature
                | Tag::EnumDeclaration
        )
}

fn selected(tag: Tag, arrows: bool) -> bool {
    scoped(tag) && (arrows || !matches!(tag, Tag::ArrowFunction))
}

pub(super) fn owner(file: &SourceFile, path: &Stack, index: usize) -> Option<Tag> {
    if let Some(frame) = path.ancestor(index)
        && let Some(info) = header(file, frame.parent)
    {
        return Some(info.tag);
    }
    None
}

fn parameter(tag: Tag) -> bool {
    matches!(tag, Tag::Parameter)
}

fn decorator_skip(parent: Tag, outer: Tag) -> usize {
    if parameter(parent) && jump::callable(outer) {
        return 2;
    }
    usize::from(scoped(parent))
}

fn after_decorator(file: &SourceFile, path: &Stack, start: usize) -> usize {
    if start < path.depth()
        && let Some(parent) = owner(file, path, start)
        && let Some(outer) = owner(file, path, start + 1)
    {
        return decorator_skip(parent, outer);
    }
    0
}

fn offset(file: &SourceFile, path: &Stack, start: usize, tag: Tag) -> usize {
    if matches!(tag, Tag::ComputedPropertyName) {
        return 2;
    }
    if matches!(tag, Tag::Decorator) {
        return after_decorator(file, path, start);
    }
    0
}

pub(super) fn nearest(file: &SourceFile, path: &Stack, arrows: bool, mut i: usize) -> Option<Tag> {
    let mut skip = 0;
    while i < path.depth() {
        let next = i + 1;
        if skip > 0 {
            skip -= 1;
        } else if let Some(tag) = owner(file, path, i) {
            if selected(tag, arrows) {
                return Some(tag);
            }
            skip = offset(file, path, next, tag);
        }
        i = next;
    }
    None
}

fn named(tag: Tag) -> bool {
    matches!(tag, Tag::FunctionDeclaration | Tag::ClassDeclaration)
}

fn start(file: &SourceFile, path: &Stack) -> usize {
    if let Some(frame) = path.ancestor(0)
        && frame.role.0 == 4
        && let Some(info) = header(file, frame.parent)
        && named(info.tag)
    {
        return 1;
    }
    0
}

pub(super) fn top_level(file: &SourceFile, path: &Stack) -> bool {
    let i = start(file, path);
    nearest(file, path, true, i).is_none()
}
