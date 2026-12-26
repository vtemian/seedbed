use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, ListMeta, Tag, child, header, items};
use crate::parser::full::roles::{first, locate, read};
use crate::text::Span;

pub(crate) struct Report {
    pub(crate) problem: Option<Issue>,
    pub(crate) comma: Option<Issue>,
}

#[derive(Clone, Copy)]
enum Policy {
    Owner(bool),
    Parameter,
}

fn signature(tag: Tag) -> bool {
    matches!(tag, Tag::IndexSignature)
}

fn class_like(tag: Tag) -> bool {
    matches!(tag, Tag::ClassDeclaration | Tag::ClassExpression)
}

fn in_class(file: &SourceFile, path: &Stack) -> bool {
    if let Some(frame) = path.ancestor(0)
        && let Some(owner) = header(file, frame.parent)
    {
        return class_like(owner.tag);
    }
    false
}

fn decorator(tag: Tag) -> bool {
    matches!(tag, Tag::Decorator)
}

fn rejected(tag: Tag, policy: Policy) -> bool {
    match policy {
        Policy::Owner(class) => {
            !(matches!(tag, Tag::ReadonlyKeyword) || class && matches!(tag, Tag::StaticKeyword))
        }
        Policy::Parameter => !decorator(tag),
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn scan_modifiers(file: &SourceFile, node: Handle, slot: usize, policy: Policy) -> Option<Header> {
    let mut i = 0;
    while let Some(handle) = child(file, node, slot, i) {
        let Some(info) = header(file, handle) else {
            return None;
        };
        if rejected(info.tag, policy) {
            return Some(info);
        }
        i += 1;
    }
    None
}

fn bad(file: &SourceFile, node: Handle, policy: Policy) -> Option<Header> {
    if let Some(slot) = locate(file, node, 2) {
        return scan_modifiers(file, node, slot, policy);
    }
    None
}

fn tail(file: &SourceFile, owner: Handle, param: Handle, key: Span) -> Option<Issue> {
    if let Some(q) = read(file, param, 5) {
        return Some(Issue {
            priority: 205,
            span: q.span,
        });
    }
    if first(file, param, 7).is_some() {
        return Some(Issue {
            priority: 206,
            span: key,
        });
    }
    if first(file, param, 6).is_none() {
        return Some(Issue {
            priority: 207,
            span: key,
        });
    }
    if child(file, owner, 2, 0).is_none()
        && let Some(info) = header(file, owner)
    {
        return Some(Issue {
            priority: 208,
            span: info.span,
        });
    }
    None
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn parameter(file: &SourceFile, owner: Handle, param: Handle, count: usize) -> Option<Issue> {
    let Some(key) = read(file, param, 4) else {
        return None;
    };
    if count != 1 {
        return Some(Issue {
            priority: 201,
            span: key.span,
        });
    }
    if let Some(dots) = read(file, param, 3) {
        return Some(Issue {
            priority: 203,
            span: dots.span,
        });
    }
    if bad(file, param, Policy::Parameter).is_some() {
        return Some(Issue {
            priority: 204,
            span: key.span,
        });
    }
    tail(file, owner, param, key.span)
}

fn trailing(list: &ListMeta) -> Option<Issue> {
    if list.count == 1 && list.trailing_comma {
        let stop = list.span.stop;
        let start = if stop == 0 { 0 } else { stop - 1 };
        return Some(Issue {
            priority: 202,
            span: Span { start, stop },
        });
    }
    None
}

fn parameters(file: &SourceFile, node: Handle, span: Span, list: &ListMeta) -> Report {
    let problem = match child(file, node, 1, 0) {
        Some(param) => parameter(file, node, param, list.count),
        None => Some(Issue {
            priority: 201,
            span,
        }),
    };
    Report {
        problem,
        comma: trailing(list),
    }
}

pub(crate) fn check_index_check(file: &SourceFile, node: Handle, path: &Stack) -> Report {
    if let Some(info) = header(file, node)
        && signature(info.tag)
    {
        if let Some(m) = bad(file, node, Policy::Owner(in_class(file, path))) {
            let problem = if decorator(m.tag) {
                None
            } else {
                Some(Issue {
                    priority: 200,
                    span: m.span,
                })
            };
            return Report {
                problem,
                comma: None,
            };
        }
        if let Some(list) = items(file, node, 1) {
            return parameters(file, node, info.span, &list);
        }
    }
    Report {
        problem: None,
        comma: None,
    }
}

#[cfg(test)]
#[path = "../../tests/unit/check/index_tests.rs"]
mod tests;
