use super::container::top_level;
use super::operand::token_at;
use super::signatures::{parent, signature};
use super::site;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::text::Span;

pub struct AwaitHits {
    pub context: Option<Span>,
    pub in_static: Option<Span>,
    pub script: Option<Span>,
}

pub struct DefaultHits {
    pub awaits: Option<Span>,
    pub yields: Option<Span>,
}

enum Fault {
    Allowed,
    Context,
    Static,
    Script,
}

enum Step {
    Stop,
    Found,
    Next(bool),
}

enum Route {
    Await,
    Yield,
    Other,
}

fn boundary(tag: Tag) -> bool {
    signature(tag) || matches!(tag, Tag::IndexSignature | Tag::JSDocFunctionType)
}

fn static_block(tag: Tag) -> bool {
    matches!(tag, Tag::ClassStaticBlockDeclaration)
}

fn parameter(tag: Tag) -> bool {
    matches!(tag, Tag::Parameter)
}

fn element(tag: Tag) -> bool {
    matches!(tag, Tag::BindingElement)
}

fn route(tag: Tag) -> Route {
    if matches!(tag, Tag::AwaitExpression) {
        return Route::Await;
    }
    if matches!(tag, Tag::YieldExpression) {
        return Route::Yield;
    }
    Route::Other
}

fn step(tag: Tag, binding: bool, initial: bool) -> Step {
    if boundary(tag) {
        return Step::Stop;
    }
    if parameter(tag) && (binding || initial) {
        return Step::Found;
    }
    Step::Next(binding || (element(tag) && initial))
}

fn inside_default(file: &SourceFile, path: &Stack) -> bool {
    let mut binding = false;
    let mut i = 0;
    while i < path.depth() {
        if let Some(frame) = path.ancestor(i)
            && let Some(info) = header(file, frame.parent)
        {
            match step(info.tag, binding, site::role(frame.role, 7)) {
                Step::Stop => return false,
                Step::Found => return true,
                Step::Next(next) => binding = next,
            }
        }
        i += 1;
    }
    false
}

fn in_static(file: &SourceFile, path: &Stack) -> bool {
    let mut i = 0;
    while i < path.depth() {
        if let Some(owner) = parent(path, i)
            && let Some(info) = header(file, owner)
        {
            if boundary(info.tag) {
                return false;
            }
            if static_block(info.tag) {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn fault(file: &SourceFile, path: &Stack, waits: bool) -> Fault {
    if in_static(file, path) {
        return Fault::Static;
    }
    if waits {
        return Fault::Allowed;
    }
    if !top_level(file, path) {
        return Fault::Context;
    }
    if file.indicator().is_some() {
        return Fault::Allowed;
    }
    Fault::Script
}

fn slots(context: Option<Span>, in_static: Option<Span>, script: Option<Span>) -> AwaitHits {
    AwaitHits {
        context,
        in_static,
        script,
    }
}

fn located(fault: &Fault, whole: Span, word: Option<Span>) -> AwaitHits {
    match fault {
        Fault::Allowed => slots(None, None, None),
        Fault::Context => slots(word, None, None),
        Fault::Static => slots(None, Some(whole), None),
        Fault::Script => slots(None, None, word),
    }
}

fn waiting(tag: Tag) -> bool {
    matches!(tag, Tag::AwaitExpression)
}

fn yielding(tag: Tag) -> bool {
    matches!(tag, Tag::YieldExpression)
}

pub(crate) fn check_await_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> AwaitHits {
    if let Some(info) = header(file, node)
        && waiting(info.tag)
    {
        let word = token_at(src, file, info.span.start);
        let fault = fault(file, path, info.flags.await_context);
        return located(&fault, info.span, word);
    }
    slots(None, None, None)
}

pub(crate) fn check_yield_check(src: &[u8], file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(info) = header(file, node)
        && yielding(info.tag)
        && !info.flags.yield_context
    {
        return token_at(src, file, info.span.start);
    }
    None
}

fn defaults(src: &[u8], file: &SourceFile, info: &Header) -> DefaultHits {
    match route(info.tag) {
        Route::Await => DefaultHits {
            awaits: Some(info.span),
            yields: None,
        },
        Route::Yield => DefaultHits {
            awaits: None,
            yields: token_at(src, file, info.span.start),
        },
        Route::Other => DefaultHits {
            awaits: None,
            yields: None,
        },
    }
}

fn suspends(tag: Tag) -> bool {
    waiting(tag) || yielding(tag)
}

pub(crate) fn check_parameter_default(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> DefaultHits {
    if let Some(info) = header(file, node)
        && suspends(info.tag)
        && inside_default(file, path)
    {
        return defaults(src, file, &info);
    }
    DefaultHits {
        awaits: None,
        yields: None,
    }
}

#[cfg(test)]
#[path = "../../tests/unit/check/suspension_tests.rs"]
mod tests;
