use super::jump::{iteration, labeled};
use super::loop_head::{restricted, static_block};
use super::operand::token_at;
use super::signatures::parent;
use super::variable_list::{declared, for_in, in_clause, list, statement};
use crate::check::flow;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::roles::read;
use crate::parser::full::{DeclarationKind, SourceFile};
use crate::text::Span;

pub struct Hits {
    pub unblocked: Option<Span>,
    pub resource_modifiers: Option<Span>,
    pub await_using: Option<Span>,
    pub static_resource: Option<Span>,
}

fn lexical(info: &Header) -> bool {
    matches!(
        info.flags.declaration,
        Some(
            DeclarationKind::Let
                | DeclarationKind::Const
                | DeclarationKind::Using
                | DeclarationKind::AwaitUsing
        )
    )
}

pub(super) fn waits(info: &Header) -> bool {
    matches!(info.flags.declaration, Some(DeclarationKind::AwaitUsing))
}

fn branch(tag: Tag) -> bool {
    matches!(tag, Tag::IfStatement | Tag::WithStatement)
}

pub(super) fn single(file: &SourceFile, path: &Stack) -> bool {
    let mut i = 0;
    while i < path.depth() {
        if let Some(owner) = parent(path, i)
            && let Some(info) = header(file, owner)
            && !labeled(info.tag)
        {
            return iteration(info.tag) || branch(info.tag);
        }
        i += 1;
    }
    false
}

fn forbidden(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::ExportKeyword | Tag::DefaultKeyword | Tag::DeclareKeyword
    )
}

fn modifier(file: &SourceFile, node: Handle) -> Option<Span> {
    let mut i = 0;
    while let Some(entry) = child(file, node, 0, i) {
        if let Some(info) = header(file, entry)
            && forbidden(info.tag)
        {
            return Some(info.span);
        }
        i += 1;
    }
    None
}

fn empty() -> Hits {
    Hits {
        unblocked: None,
        resource_modifiers: None,
        await_using: None,
        static_resource: None,
    }
}

fn declared_in(file: &SourceFile, node: Handle, path: &Stack, span: Span) -> Hits {
    if let Some(info) = read(file, node, 30) {
        let unblocked = if lexical(&info) && single(file, path) {
            Some(span)
        } else {
            None
        };
        let resource_modifiers = if declared(&info) {
            modifier(file, node)
        } else {
            None
        };
        return Hits {
            unblocked,
            resource_modifiers,
            ..empty()
        };
    }
    empty()
}

fn placed(file: &SourceFile, path: &Stack) -> bool {
    if let Some(owner) = parent(path, 0)
        && let Some(info) = header(file, owner)
    {
        if for_in(info.tag) {
            return false;
        }
        return !(statement(info.tag) && in_clause(file, path));
    }
    false
}

fn waiting(src: &[u8], file: &SourceFile, path: &Stack, info: &Header) -> Hits {
    if waits(info) && !info.flags.ambient && placed(file, path) {
        if static_block(flow::boundary(file, path)) {
            return Hits {
                static_resource: Some(info.span),
                ..empty()
            };
        }
        if restricted(file, path, info.flags.await_context) {
            return Hits {
                await_using: token_at(src, file, info.span.start),
                ..empty()
            };
        }
    }
    empty()
}

pub(crate) fn check_variable_context(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Hits {
    if let Some(info) = header(file, node) {
        if statement(info.tag) {
            return declared_in(file, node, path, info.span);
        }
        if list(info.tag) {
            return waiting(src, file, path, &info);
        }
    }
    empty()
}

#[cfg(test)]
#[path = "../../tests/unit/check/resource_tests.rs"]
mod tests;
