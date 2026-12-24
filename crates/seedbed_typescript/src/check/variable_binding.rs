use super::parameter_check::{element, pattern};
use super::reference::iteration;
use super::signatures::{has, identifier_tag, parent};
use super::site;
use super::variable_list::{list, resource, statement};
use crate::parser::full::check_keys::{Spelling, spells};
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::roles::read;
use crate::parser::full::{DeclarationKind, SourceFile};
use crate::text::Span;

pub struct Hits {
    pub missing_initializer: Option<Span>,
    pub destructuring: Option<Span>,
    pub resource_pattern: Option<Span>,
    pub definite_initializer: Option<Span>,
    pub definite_type: Option<Span>,
    pub definite_context: Option<Span>,
    pub let_name: Option<Span>,
}

#[derive(Clone, Copy)]
enum Fault {
    Missing,
    Destructuring,
    Resource,
    Initializer,
    Untyped,
    Context,
}

struct Site {
    kind: DeclarationKind,
    ambient: bool,
    iterates: bool,
    direct: bool,
}

struct Report {
    fault: Fault,
    span: Span,
}

enum Hop {
    Climb,
    Declared,
    Stop,
}

fn declaration(tag: Tag) -> bool {
    matches!(tag, Tag::VariableDeclaration)
}

fn constant(kind: DeclarationKind) -> bool {
    matches!(kind, DeclarationKind::Const)
}

fn variable(kind: DeclarationKind) -> bool {
    matches!(kind, DeclarationKind::Var)
}

fn site(file: &SourceFile, path: &Stack, info: &Header) -> Option<Site> {
    if let Some(owner) = parent(path, 0)
        && let Some(outer) = parent(path, 1)
        && let Some(declared) = header(file, owner)
        && list(declared.tag)
        && let Some(kind) = declared.flags.declaration
        && let Some(above) = header(file, outer)
    {
        return Some(Site {
            kind,
            ambient: info.flags.ambient || declared.flags.ambient,
            iterates: iteration(above.tag),
            direct: statement(above.tag),
        });
    }
    None
}

fn uninitialized(place: &Site, key: Tag) -> Option<Fault> {
    if place.iterates || place.ambient {
        return None;
    }
    if pattern(key) {
        return Some(Fault::Destructuring);
    }
    if constant(place.kind) || resource(place.kind) {
        return Some(Fault::Missing);
    }
    None
}

fn named(place: &Site, key: Tag, initialized: bool) -> Option<Fault> {
    if pattern(key) && resource(place.kind) {
        return Some(Fault::Resource);
    }
    if initialized {
        return None;
    }
    uninitialized(place, key)
}

fn definite(place: &Site, initialized: bool, typed: bool) -> Option<Fault> {
    if initialized {
        return Some(Fault::Initializer);
    }
    if !typed {
        return Some(Fault::Untyped);
    }
    if place.ambient || !place.direct {
        return Some(Fault::Context);
    }
    None
}

fn asserted(file: &SourceFile, node: Handle, place: &Site, initialized: bool) -> Option<Report> {
    if let Some(bang) = read(file, node, 24) {
        let typed = has(file, node, 6);
        if let Some(fault) = definite(place, initialized, typed) {
            return Some(Report {
                fault,
                span: bang.span,
            });
        }
    }
    None
}

fn report(file: &SourceFile, node: Handle, path: &Stack, info: &Header) -> Option<Report> {
    if let Some(place) = site(file, path, info)
        && let Some(key) = read(file, node, 4)
    {
        let initialized = has(file, node, 7);
        if let Some(fault) = named(&place, key.tag, initialized) {
            return Some(Report {
                fault,
                span: key.span,
            });
        }
        return asserted(file, node, &place, initialized);
    }
    None
}

fn hop(inner: Tag, outer: Tag) -> Hop {
    if element(inner) && pattern(outer) {
        return Hop::Climb;
    }
    if declaration(inner) && list(outer) {
        return Hop::Declared;
    }
    Hop::Stop
}

fn declared_by(file: &SourceFile, path: &Stack) -> Option<DeclarationKind> {
    let mut i = 0;
    while i < path.depth() {
        if let Some(frame) = path.ancestor(i)
            && let Some(outer) = path.ancestor(i + 1)
            && site::role(frame.role, 4)
            && let Some(inner) = header(file, frame.parent)
            && let Some(above) = header(file, outer.parent)
        {
            match hop(inner.tag, above.tag) {
                Hop::Climb => {}
                Hop::Declared => return above.flags.declaration,
                Hop::Stop => return None,
            }
        } else {
            return None;
        }
        i += 2;
    }
    None
}

fn let_name(src: &[u8], file: &SourceFile, path: &Stack, info: &Header) -> Option<Span> {
    if identifier_tag(info.tag)
        && spells(src, info.span, Spelling::Scalar, b"let")
        && let Some(kind) = declared_by(file, path)
        && !variable(kind)
    {
        return Some(info.span);
    }
    None
}

fn empty() -> Hits {
    Hits {
        missing_initializer: None,
        destructuring: None,
        resource_pattern: None,
        definite_initializer: None,
        definite_type: None,
        definite_context: None,
        let_name: None,
    }
}

fn located(issue: &Report) -> Hits {
    let mut hits = empty();
    let span = Some(issue.span);
    match issue.fault {
        Fault::Missing => hits.missing_initializer = span,
        Fault::Destructuring => hits.destructuring = span,
        Fault::Resource => hits.resource_pattern = span,
        Fault::Initializer => hits.definite_initializer = span,
        Fault::Untyped => hits.definite_type = span,
        Fault::Context => hits.definite_context = span,
    }
    hits
}

pub(crate) fn check_variable_binding(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Hits {
    if let Some(info) = header(file, node) {
        if declaration(info.tag) {
            return match report(file, node, path, &info) {
                Some(issue) => located(&issue),
                None => empty(),
            };
        }
        return Hits {
            let_name: let_name(src, file, path, &info),
            ..empty()
        };
    }
    empty()
}

#[cfg(test)]
#[path = "../../tests/unit/check/binding_tests.rs"]
mod tests;
