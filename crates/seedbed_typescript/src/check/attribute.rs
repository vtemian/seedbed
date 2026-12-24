use alloc::vec::Vec;

use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{Header, Tag, child, header, items};
use crate::text::Span;
use key::Key;

mod key;

fn namespaced(tag: Tag) -> bool {
    matches!(tag, Tag::JsxNamespacedName)
}

fn expression(tag: Tag) -> bool {
    matches!(tag, Tag::JsxExpression)
}

fn property(tag: Tag) -> bool {
    matches!(tag, Tag::JsxAttribute)
}

fn attributes(tag: Tag) -> bool {
    matches!(tag, Tag::JsxAttributes)
}

fn spelling(file: &SourceFile, node: Handle, name: &Header) -> Key {
    if namespaced(name.tag)
        && let Some(ns) = child(file, node, 0, 0)
        && let Some(left) = header(file, ns)
        && let Some(local) = child(file, node, 1, 0)
        && let Some(right) = header(file, local)
    {
        return Key {
            first: left.span,
            second: Some(right.span),
        };
    }
    Key {
        first: name.span,
        second: None,
    }
}

fn empty(file: &SourceFile, value: Option<Handle>) -> Option<Span> {
    if let Some(node) = value
        && let Some(info) = header(file, node)
        && expression(info.tag)
        && child(file, node, 1, 0).is_none()
    {
        return Some(info.span);
    }
    None
}

struct Entry {
    spelling: Key,
    span: Span,
    empty: Option<Span>,
}

fn read(file: &SourceFile, node: Handle) -> Option<Entry> {
    if let Some(info) = header(file, node)
        && property(info.tag)
        && let Some(id) = child(file, node, 0, 0)
        && let Some(name) = header(file, id)
    {
        let span = name.span;
        let spelling = spelling(file, id, &name);
        let value = child(file, node, 1, 0);
        return Some(Entry {
            spelling,
            span,
            empty: empty(file, value),
        });
    }
    None
}

fn properties(src: &[u8], file: &SourceFile, node: Handle, count: usize) -> Option<(bool, Span)> {
    let mut seen = Vec::new();
    let mut i = 0;
    while i < count {
        if let Some(handle) = child(file, node, 0, i)
            && let Some(entry) = read(file, handle)
        {
            if key::contains(src, &seen, entry.spelling) {
                return Some((true, entry.span));
            }
            if let Some(span) = entry.empty {
                return Some((false, span));
            }
            seen.push(entry.spelling);
        }
        i += 1;
    }
    None
}

pub(crate) fn attribute_problem(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
) -> Option<(bool, Span)> {
    if let Some(info) = header(file, node)
        && attributes(info.tag)
        && let Some(list) = items(file, node, 0)
    {
        return properties(src, file, node, list.count);
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/attribute_tests.rs"]
mod tests;
