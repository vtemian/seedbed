use super::flow::word;
use super::parameter_check::{element, pattern};
use super::receiver_check::placed;
use super::reference;
use super::signatures::has;
use super::variable_list::trailing;
use super::write::{literal, path, simple};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header, items};
use crate::parser::full::roles::{first, read};
use crate::text::Span;
use crate::token::TokenKind;

pub struct RestHits {
    pub last: Option<Span>,
    pub comma: Option<Span>,
    pub renamed: Option<Span>,
    pub initializer: Option<Span>,
}

pub struct SpreadHits {
    pub last_array: Option<Span>,
    pub last_object: Option<Span>,
    pub initializer: Option<Span>,
    pub nested: Option<Span>,
    pub target: Option<Span>,
    pub optional: Option<Span>,
}

#[derive(Clone, Copy)]
struct Position {
    last: bool,
    comma: Option<Span>,
}

enum Spread {
    Array,
    Object,
    Other,
}

fn spread(tag: Tag) -> Spread {
    if matches!(tag, Tag::SpreadElement) {
        return Spread::Array;
    }
    if matches!(tag, Tag::SpreadAssignment) {
        return Spread::Object;
    }
    Spread::Other
}

fn spreads(tag: Tag) -> bool {
    matches!(tag, Tag::SpreadElement | Tag::SpreadAssignment)
}

fn rest_name(file: &SourceFile, node: Handle, tag: Tag) -> Option<Header> {
    if element(tag) && has(file, node, 3) {
        return read(file, node, 4);
    }
    None
}

fn eligible(file: &SourceFile, node: Handle, path: &Stack, tag: Tag, owner: Tag) -> bool {
    if literal(owner) {
        return spreads(tag) && path::assigned(file, path, 1);
    }
    pattern(owner) && rest_name(file, node, tag).is_some()
}

fn located(file: &SourceFile, owner: Handle, span: Span) -> Option<Position> {
    if let Some(xs) = items(file, owner, 0)
        && xs.count > 0
        && let Some(end) = child(file, owner, 0, xs.count - 1)
        && let Some(info) = header(file, end)
    {
        return Some(Position {
            last: placed(info.span, span),
            comma: trailing(&xs),
        });
    }
    None
}

fn position(file: &SourceFile, node: Handle, path: &Stack, info: &Header) -> Option<Position> {
    if let Some(frame) = path.ancestor(0)
        && let Some(outer) = header(file, frame.parent)
        && eligible(file, node, path, info.tag, outer.tag)
    {
        return located(file, frame.parent, info.span);
    }
    None
}

fn comma(place: Option<Position>) -> Option<Span> {
    if let Some(found) = place
        && found.last
    {
        return found.comma;
    }
    None
}

fn early(place: Option<Position>, span: Span) -> Option<Span> {
    if let Some(found) = place
        && !found.last
    {
        return Some(span);
    }
    None
}

fn present(enabled: bool, span: Span) -> Option<Span> {
    if enabled { Some(span) } else { None }
}

pub(crate) fn check_rest_pattern(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> RestHits {
    let mut hits = RestHits {
        last: None,
        comma: None,
        renamed: None,
        initializer: None,
    };
    if let Some(info) = header(file, node) {
        let place = position(file, node, path, &info);
        hits.comma = comma(place);
        if let Some(key) = rest_name(file, node, info.tag) {
            hits.last = early(place, key.span);
            hits.renamed = present(has(file, node, 46), key.span);
            if has(file, node, 7) {
                hits.initializer = word(src, file, key.span.stop, TokenKind::Equal);
            }
        }
    }
    hits
}

fn grouped(tag: Tag) -> bool {
    matches!(tag, Tag::ParenthesizedExpression)
}

fn destructures(file: &SourceFile, mut node: Handle) -> bool {
    while let Some(info) = header(file, node) {
        if !grouped(info.tag) {
            return literal(info.tag);
        }
        let Some(inner) = first(file, node, 10) else {
            return false;
        };
        node = inner;
    }
    false
}

fn empty() -> SpreadHits {
    SpreadHits {
        last_array: None,
        last_object: None,
        initializer: None,
        nested: None,
        target: None,
        optional: None,
    }
}

fn default_value(file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(expr) = first(file, node, 10)
        && let Some(info) = header(file, expr)
        && simple(file, expr, info.tag)
        && let Some(op) = read(file, expr, 101)
    {
        return Some(op.span);
    }
    None
}

fn array(file: &SourceFile, node: Handle, info: &Header, last: bool) -> SpreadHits {
    if last {
        return SpreadHits {
            initializer: default_value(file, node),
            ..empty()
        };
    }
    SpreadHits {
        last_array: Some(info.span),
        ..empty()
    }
}

fn object(src: &[u8], file: &SourceFile, node: Handle, last_object: Option<Span>) -> SpreadHits {
    if let Some(expr) = first(file, node, 10)
        && let Some(info) = header(file, expr)
    {
        if destructures(file, expr) {
            return SpreadHits {
                last_object,
                nested: Some(info.span),
                ..empty()
            };
        }
        if !simple(file, expr, info.tag) {
            let found = reference::check(src, file, expr);
            return SpreadHits {
                last_object,
                target: found.invalid,
                optional: found.optional,
                ..empty()
            };
        }
    }
    SpreadHits {
        last_object,
        ..empty()
    }
}

pub(crate) fn check_spread_pattern(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> SpreadHits {
    if let Some(info) = header(file, node)
        && let Some(place) = position(file, node, path, &info)
    {
        return match spread(info.tag) {
            Spread::Array => array(file, node, &info, place.last),
            Spread::Object => object(src, file, node, present(!place.last, info.span)),
            Spread::Other => empty(),
        };
    }
    empty()
}

#[cfg(test)]
#[path = "../../tests/unit/check/pattern_tests.rs"]
mod tests;
