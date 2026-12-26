use super::method_check::object_tag;
use super::signatures::{has, parent};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Tag, header};
use crate::parser::full::roles::read;
use crate::text::Span;

pub(super) mod marks;

fn eligible(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::FunctionDeclaration | Tag::FunctionExpression | Tag::MethodDeclaration
    )
}

fn reported_object(file: &SourceFile, path: &Stack, method: Option<Issue>) -> bool {
    if method.is_some()
        && let Some(p) = parent(path, 0)
        && let Some(owner) = header(file, p)
    {
        return object_tag(owner.tag);
    }
    false
}

fn star_issue(file: &SourceFile, node: Handle, ambient: bool, star: Span) -> Option<Issue> {
    if ambient {
        return Some(marks::emit_ambient(star));
    }
    if has(file, node, 21) {
        return None;
    }
    Some(marks::emit_missing_body(star))
}

pub(crate) fn check_generator_check(
    file: &SourceFile,
    node: Handle,
    path: &Stack,
    method: Option<Issue>,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && eligible(info.tag)
        && let Some(star) = read(file, node, 23)
    {
        if reported_object(file, path, method) {
            return None;
        }
        return star_issue(file, node, info.flags.ambient, star.span);
    }
    None
}
