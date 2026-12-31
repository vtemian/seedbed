use super::jump::callable;
use super::site::role;
use super::strict::prologue;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::roles::{first, locate, read};
use crate::text::Span;

pub struct Hits {
    pub parameter: Option<Span>,
    pub statement: Option<Span>,
}

enum Site {
    Parameter,
    Statement,
    Other,
}

fn site(tag: Tag) -> Site {
    if matches!(tag, Tag::Parameter) {
        return Site::Parameter;
    }
    if matches!(tag, Tag::ExpressionStatement) {
        return Site::Statement;
    }
    Site::Other
}

fn pattern(tag: Tag) -> bool {
    matches!(tag, Tag::ArrayBindingPattern | Tag::ObjectBindingPattern)
}

fn block(tag: Tag) -> bool {
    matches!(tag, Tag::Block)
}

fn complex(file: &SourceFile, node: Handle) -> bool {
    if first(file, node, 7).is_some() || first(file, node, 3).is_some() {
        return true;
    }
    if let Some(key) = read(file, node, 4) {
        return pattern(key.tag);
    }
    false
}

fn any_in(file: &SourceFile, owner: Handle, slot: usize) -> bool {
    let mut i = 0;
    while let Some(entry) = child(file, owner, slot, i) {
        if complex(file, entry) {
            return true;
        }
        i += 1;
    }
    false
}

fn any_complex(file: &SourceFile, owner: Handle) -> bool {
    if let Some(slot) = locate(file, owner, 20) {
        return any_in(file, owner, slot);
    }
    false
}

fn parameter(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
    request: (Span, bool),
) -> Option<Span> {
    let (span, cooked) = request;
    if complex(file, node)
        && let Some(frame) = path.ancestor(0)
        && role(frame.role, 20)
        && let Some(owner) = header(file, frame.parent)
        && callable(owner.tag)
        && let Some(body) = first(file, frame.parent, 21)
        && prologue(src, file, body, cooked).is_some()
    {
        return Some(span);
    }
    None
}

fn same(a: Span, b: Span) -> bool {
    a.start == b.start && a.stop == b.stop
}

fn selected(src: &[u8], file: &SourceFile, body: Handle, span: Span) -> bool {
    if let Some(found) = prologue(src, file, body, true) {
        return same(found, span);
    }
    false
}

fn within(file: &SourceFile, path: &Stack) -> Option<Handle> {
    if let Some(inner) = path.ancestor(0)
        && let Some(info) = header(file, inner.parent)
        && block(info.tag)
        && let Some(outer) = path.ancestor(1)
        && role(outer.role, 21)
        && let Some(owner) = header(file, outer.parent)
        && callable(owner.tag)
        && any_complex(file, outer.parent)
    {
        return Some(inner.parent);
    }
    None
}

fn statement(src: &[u8], file: &SourceFile, path: &Stack, span: Span) -> Option<Span> {
    if let Some(body) = within(file, path)
        && selected(src, file, body, span)
    {
        return Some(span);
    }
    None
}

fn hits(parameter: Option<Span>, statement: Option<Span>) -> Hits {
    Hits {
        parameter,
        statement,
    }
}

pub(crate) fn check_directives(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Hits {
    match site(info.tag) {
        Site::Parameter => hits(parameter(src, file, node, path, (info.span, true)), None),
        Site::Statement => hits(None, statement(src, file, path, info.span)),
        Site::Other => hits(None, None),
    }
}

pub(crate) fn strict_parameter(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Option<Span> {
    match site(info.tag) {
        Site::Parameter => parameter(src, file, node, path, (info.span, false)),
        Site::Statement | Site::Other => None,
    }
}
