use crate::check::{container, meta};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Tag, header};
use crate::text::Span;

mod owner;

#[derive(Clone, Copy)]
enum Fault {
    Computed,
    Call,
    Member,
    Base,
}

fn illegal(call: bool, computed: bool) -> Fault {
    if computed {
        Fault::Computed
    } else if call {
        Fault::Call
    } else {
        Fault::Member
    }
}

fn decorator_owner(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::Constructor
            | Tag::PropertyDeclaration
            | Tag::MethodDeclaration
            | Tag::GetAccessor
            | Tag::SetAccessor
            | Tag::IndexSignature
            | Tag::ClassStaticBlockDeclaration
            | Tag::SemicolonClassElement
    )
}

fn parameter(tag: Tag) -> bool {
    matches!(tag, Tag::Parameter)
}

fn after_decorator(file: &SourceFile, stack: &Stack, start: usize) -> usize {
    if start < stack.depth()
        && let Some(first) = container::owner(file, stack, start)
        && let Some(second) = container::owner(file, stack, start + 1)
    {
        if parameter(first) && decorator_owner(second) {
            return 2;
        }
        if decorator_owner(first) {
            return 1;
        }
    }
    0
}

enum Route {
    Computed,
    Decorator,
    Arrow,
    Boundary,
    Member,
    Pass,
}

fn route(tag: Tag) -> Route {
    if matches!(tag, Tag::ComputedPropertyName) {
        return Route::Computed;
    }
    if matches!(tag, Tag::Decorator) {
        return Route::Decorator;
    }
    if matches!(tag, Tag::ArrowFunction) {
        return Route::Arrow;
    }
    if matches!(tag, Tag::FunctionDeclaration | Tag::FunctionExpression) {
        return Route::Boundary;
    }
    if matches!(
        tag,
        Tag::PropertyDeclaration
            | Tag::PropertySignature
            | Tag::MethodDeclaration
            | Tag::MethodSignature
            | Tag::Constructor
            | Tag::GetAccessor
            | Tag::SetAccessor
            | Tag::ClassStaticBlockDeclaration
    ) {
        return Route::Member;
    }
    Route::Pass
}

fn search(file: &SourceFile, stack: &Stack, call: bool) -> Option<Fault> {
    let mut i = 0;
    let mut skip = 0;
    let mut computed = false;
    while i < stack.depth() {
        let next = i + 1;
        if skip > 0 {
            skip -= 1;
        } else if let Some(frame) = stack.ancestor(i)
            && let Some(info) = header(file, frame.parent)
        {
            match route(info.tag) {
                Route::Computed => {
                    computed = true;
                    skip = 1;
                }
                Route::Decorator => skip = after_decorator(file, stack, next),
                Route::Arrow if call => return Some(illegal(call, computed)),
                Route::Boundary => return Some(illegal(call, computed)),
                Route::Member => {
                    let query = owner::Query {
                        call,
                        computed,
                        member: frame.parent,
                        tag: info.tag,
                    };
                    return owner::resolve(file, stack, next, query);
                }
                Route::Arrow | Route::Pass => {}
            }
        }
        i = next;
    }
    Some(illegal(call, computed))
}

pub struct Hits {
    pub computed: Option<Span>,
    pub call: Option<Span>,
    pub member: Option<Span>,
    pub base: Option<Span>,
}

fn slots(issue: Option<Fault>, s: Span) -> Hits {
    let mut hits = Hits {
        computed: None,
        call: None,
        member: None,
        base: None,
    };
    match issue {
        Some(Fault::Computed) => hits.computed = Some(s),
        Some(Fault::Call) => hits.call = Some(s),
        Some(Fault::Member) => hits.member = Some(s),
        Some(Fault::Base) => hits.base = Some(s),
        None => {}
    }
    hits
}

fn keyword(tag: Tag) -> bool {
    matches!(tag, Tag::SuperKeyword)
}

pub(crate) fn check_super_check(file: &SourceFile, node: Handle, stack: &Stack) -> Hits {
    if let Some(info) = header(file, node)
        && keyword(info.tag)
    {
        let call = meta::called(file, stack);
        return slots(search(file, stack, call), info.span);
    }
    slots(None, Span { start: 0, stop: 0 })
}

#[cfg(test)]
#[path = "../../tests/unit/check/context_tests.rs"]
mod tests;
