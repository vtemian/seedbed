use super::signatures::{has, parameters, parent, signature};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{ListMeta, Tag, child, header, items};
use crate::parser::full::roles::read;
use crate::text::Span;

pub(super) mod marks;

enum Action {
    Stop(Option<Issue>),
    More(bool),
}

struct Tail {
    later: bool,
    dots: Span,
    key: Span,
}

fn trailing(list: &ListMeta) -> Issue {
    let stop = list.span.stop;
    let start = if stop == 0 { 0 } else { stop - 1 };
    marks::emit_rest_comma(Span { start, stop })
}

fn rest(file: &SourceFile, p: Handle, list: &ListMeta, tail: &Tail) -> Option<Issue> {
    if tail.later {
        return Some(marks::emit_rest_last(tail.dots));
    }
    if let Some(q) = read(file, p, 5) {
        return Some(marks::emit_rest_optional(q.span));
    }
    if has(file, p, 7) {
        return Some(marks::emit_rest_initializer(tail.key));
    }
    if list.trailing_comma
        && let Some(info) = header(file, p)
        && !info.flags.ambient
    {
        return Some(trailing(list));
    }
    None
}

fn ordinary(file: &SourceFile, p: Handle, key: Span, seen: bool) -> Action {
    let marked = has(file, p, 5);
    let init = has(file, p, 7);
    if marked && init {
        return Action::Stop(Some(marks::emit_optional_initializer(key)));
    }
    if seen && !marked && !init {
        return Action::Stop(Some(marks::emit_required_after_optional(key)));
    }
    Action::More(seen || marked)
}

fn consider(file: &SourceFile, p: Handle, list: &ListMeta, seen: bool, later: bool) -> Action {
    let Some(key) = read(file, p, 4) else {
        return Action::Stop(None);
    };
    if let Some(dots) = read(file, p, 3) {
        let tail = Tail {
            later,
            dots: dots.span,
            key: key.span,
        };
        return Action::Stop(rest(file, p, list, &tail));
    }
    ordinary(file, p, key.span, seen)
}

fn scan(file: &SourceFile, node: Handle, slot: usize, list: &ListMeta) -> Option<Issue> {
    let mut i = 0;
    let mut seen = false;
    while let Some(p) = child(file, node, slot, i) {
        let j = i + 1;
        match consider(file, p, list, seen, j < list.count) {
            Action::Stop(report) => return report,
            Action::More(next) => seen = next,
        }
        i = j;
    }
    None
}

pub(super) fn pattern(tag: Tag) -> bool {
    matches!(tag, Tag::ArrayBindingPattern | Tag::ObjectBindingPattern)
}

fn parameter(tag: Tag) -> bool {
    matches!(tag, Tag::Parameter)
}

pub(super) fn element(tag: Tag) -> bool {
    matches!(tag, Tag::BindingElement)
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn binding_owner(file: &SourceFile, path: &Stack) -> Option<Handle> {
    let mut i = 0;
    while let Some(a) = path.ancestor(i) {
        let Some(left) = header(file, a.parent) else {
            return None;
        };
        if !pattern(left.tag) {
            return None;
        }
        i += 1;
        let Some(b) = path.ancestor(i) else {
            return None;
        };
        if b.role.0 != 4 {
            return None;
        }
        let Some(right) = header(file, b.parent) else {
            return None;
        };
        i += 1;
        if parameter(right.tag) {
            return parent(path, i);
        }
        if !element(right.tag) {
            return None;
        }
    }
    None
}

fn binding(file: &SourceFile, p: Handle, path: &Stack) -> Option<Issue> {
    if has(file, p, 7)
        && !has(file, p, 46)
        && let Some(owner) = binding_owner(file, path)
        && let Some(info) = header(file, owner)
        && signature(info.tag)
        && !has(file, owner, 21)
        && let Some(key) = read(file, p, 4)
    {
        return Some(marks::emit_bodyless_default(key.span));
    }
    None
}

fn under(file: &SourceFile, p: Handle, span: Span, path: &Stack) -> Option<Issue> {
    if let Some(owner) = parent(path, 0)
        && let Some(info) = header(file, owner)
        && signature(info.tag)
    {
        let body = has(file, owner, 21);
        if has(file, p, 7) {
            if !body {
                return Some(marks::emit_bodyless_default(span));
            }
        } else if body
            && has(file, p, 5)
            && let Some(key) = read(file, p, 4)
            && pattern(key.tag)
        {
            return Some(marks::emit_binding_optional(span));
        }
    }
    None
}

pub(crate) fn check_parameter_check(
    _src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        if let Some(slot) = parameters(info.tag) {
            if let Some(list) = items(file, node, slot) {
                return scan(file, node, slot, &list);
            }
        } else if element(info.tag) {
            return binding(file, node, path);
        } else if parameter(info.tag) {
            return under(file, node, info.span, path);
        }
    }
    None
}
