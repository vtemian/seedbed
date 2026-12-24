use super::accessor_check::class_like;
use super::operand::token_at;
use super::reserved_type_name::{decoded, reserved};
use super::signatures::{has, signature};
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Key, present_equal};
use crate::parser::full::check_stack::{Frame, Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::roles::{locate, read};
use crate::text::Span;

pub(super) mod marks;

fn parameter(tag: Tag) -> bool {
    matches!(tag, Tag::TypeParameter)
}

fn variance(tag: Tag) -> bool {
    !matches!(
        tag,
        Tag::ClassDeclaration
            | Tag::ClassExpression
            | Tag::InterfaceDeclaration
            | Tag::TypeAliasDeclaration
    )
}

fn const_token(tag: Tag) -> bool {
    matches!(tag, Tag::ConstKeyword)
}

fn input(tag: Tag) -> bool {
    matches!(tag, Tag::InKeyword)
}

fn output(tag: Tag) -> bool {
    matches!(tag, Tag::OutKeyword)
}

#[derive(Clone, Copy)]
struct Seen {
    input: bool,
    output: bool,
}

fn remember(prior: Seen, tag: Tag) -> Seen {
    Seen {
        input: input(tag) || prior.input,
        output: output(tag) || prior.output,
    }
}

fn modifier(owner: Tag, prior: Seen, info: &Header) -> Option<Issue> {
    let tag = info.tag;
    if const_token(tag) {
        if !signature(owner) && !class_like(owner) {
            return Some(marks::emit_constant(info.span));
        }
        return None;
    }
    if !input(tag) && !output(tag) {
        return Some(marks::emit_modifier(info.span));
    }
    if variance(owner) {
        return Some(marks::emit_variance(info.span));
    }
    if input(tag) {
        if prior.input {
            return Some(marks::emit_repeated(info.span));
        }
        if prior.output {
            return Some(marks::emit_order(info.span));
        }
    } else if prior.output {
        return Some(marks::emit_repeated(info.span));
    }
    None
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn modifiers(file: &SourceFile, node: Handle, owner: Tag) -> Option<Issue> {
    let mut i = 0;
    let mut seen = Seen {
        input: false,
        output: false,
    };
    while let Some(h) = child(file, node, 0, i) {
        let Some(info) = header(file, h) else {
            return None;
        };
        if let Some(issue) = modifier(owner, seen, &info) {
            return Some(issue);
        }
        seen = remember(seen, info.tag);
        i += 1;
    }
    None
}

struct Search {
    parent: Handle,
    start: usize,
    key: Option<Key>,
}

#[derive(Clone, Copy)]
struct Totals {
    defaulted: bool,
    duplicate: bool,
}

fn prior_key(src: &[u8], file: &SourceFile, node: Handle) -> Option<Key> {
    match read(file, node, 4) {
        Some(info) => decoded(src, &info),
        None => None,
    }
}

fn updated(src: &[u8], file: &SourceFile, node: Handle, key: Option<Key>, known: Totals) -> Totals {
    let defaulted = known.defaulted || has(file, node, 84);
    if known.duplicate {
        return Totals {
            defaulted,
            duplicate: true,
        };
    }
    let previous = prior_key(src, file, node);
    Totals {
        defaulted,
        duplicate: present_equal(src, key, previous),
    }
}

fn before(src: &[u8], file: &SourceFile, parameter_search: &Search) -> Totals {
    let mut known = Totals {
        defaulted: false,
        duplicate: false,
    };
    let Some(slot) = locate(file, parameter_search.parent, 19) else {
        return known;
    };
    let mut i = 0;
    while let Some(h) = child(file, parameter_search.parent, slot, i) {
        let Some(info) = header(file, h) else {
            break;
        };
        if info.span.start >= parameter_search.start {
            break;
        }
        known = updated(src, file, h, parameter_search.key, known);
        i += 1;
    }
    known
}

fn finish(file: &SourceFile, node: Handle, span: Span, key: Span, known: Totals) -> Option<Issue> {
    if !has(file, node, 84) && known.defaulted {
        return Some(marks::emit_required(span));
    }
    if known.duplicate {
        return Some(marks::emit_duplicate(key));
    }
    None
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn parameter_name(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    frame: Frame,
    span: Span,
) -> Option<Issue> {
    let Some(key) = read(file, node, 4) else {
        return None;
    };
    let decoded_name = decoded(src, &key);
    if reserved(src, decoded_name) {
        return Some(marks::emit_reserved(key.span));
    }
    if let Some(expr) = read(file, node, 10) {
        if let Some(operand) = token_at(src, file, expr.span.start) {
            return Some(marks::emit_constraint(operand));
        }
        return None;
    }
    if frame.role.0 != 19 {
        return None;
    }
    let search = Search {
        parent: frame.parent,
        start: span.start,
        key: decoded_name,
    };
    let known = before(src, file, &search);
    finish(file, node, span, key.span, known)
}

pub(crate) fn check_generic_parameter(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && parameter(info.tag)
        && let Some(frame) = path.ancestor(0)
        && let Some(owner) = header(file, frame.parent)
    {
        if let Some(issue) = modifiers(file, node, owner.tag) {
            return Some(issue);
        }
        return parameter_name(src, file, node, frame, info.span);
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/generic_tests.rs"]
mod tests;
