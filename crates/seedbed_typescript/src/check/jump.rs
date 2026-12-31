use crate::check::flow::is_boundary;
use crate::parser::full::check_keys::{Key, Spelling, present_equal, read};
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::{SourceFile, roles};
use crate::text::Span;

#[derive(Clone, Copy)]
enum Fault {
    UnboundBreak,
    UnboundContinue,
    CrossFunction,
    BreakTarget,
    ContinueTarget,
}

#[derive(Clone, Copy)]
struct Query {
    continuing: bool,
    label: Option<Key>,
    iteration: bool,
}

enum Transition {
    More(bool),
    Done(Option<Fault>),
}

pub(super) fn labeled(tag: Tag) -> bool {
    matches!(tag, Tag::LabeledStatement)
}

pub(super) fn callable(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::FunctionDeclaration
            | Tag::FunctionExpression
            | Tag::ArrowFunction
            | Tag::Constructor
            | Tag::MethodDeclaration
            | Tag::GetAccessor
            | Tag::SetAccessor
    )
}

pub(super) fn iteration(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::ForStatement
            | Tag::ForInStatement
            | Tag::ForOfStatement
            | Tag::WhileStatement
            | Tag::DoStatement
    )
}

fn switch(tag: Tag) -> bool {
    matches!(tag, Tag::SwitchStatement)
}

fn key(src: &[u8], file: &SourceFile, node: Handle) -> Option<Key> {
    if let Some(word) = roles::read(file, node, 34) {
        return read(src, word.span, Spelling::Scalar);
    }
    None
}

fn same(src: &[u8], file: &SourceFile, parent: Handle, label: Option<Key>) -> bool {
    let candidate = key(src, file, parent);
    present_equal(src, label, candidate)
}

fn fallback(continuing: bool, named: bool) -> Fault {
    match (continuing, named) {
        (true, true) => Fault::ContinueTarget,
        (true, false) => Fault::UnboundContinue,
        (false, true) => Fault::BreakTarget,
        (false, false) => Fault::UnboundBreak,
    }
}

fn pass(tag: Tag, continuing: bool, named: bool) -> Transition {
    let loop_node = iteration(tag);
    if !named && (loop_node || (!continuing && switch(tag))) {
        return Transition::Done(None);
    }
    Transition::More(loop_node)
}

fn step(src: &[u8], file: &SourceFile, parent: Handle, tag: Tag, query: Query) -> Transition {
    if is_boundary(tag) {
        return Transition::Done(Some(Fault::CrossFunction));
    }
    if labeled(tag) {
        if same(src, file, parent, query.label) {
            if query.continuing && !query.iteration {
                return Transition::Done(Some(Fault::ContinueTarget));
            }
            return Transition::Done(None);
        }
        return Transition::More(query.iteration);
    }
    pass(tag, query.continuing, query.label.is_some())
}

fn target(src: &[u8], file: &SourceFile, path: &Stack, mut query: Query) -> Option<Fault> {
    let mut i = 0;
    while i < path.depth() {
        if let Some(frame) = path.ancestor(i)
            && let Some(info) = header(file, frame.parent)
        {
            match step(src, file, frame.parent, info.tag, query) {
                Transition::More(next) => query.iteration = next,
                Transition::Done(fault) => return fault,
            }
        }
        i += 1;
    }
    Some(fallback(query.continuing, query.label.is_some()))
}

fn label_boundary(tag: Tag, static_blocks: bool) -> bool {
    if static_blocks {
        is_boundary(tag)
    } else {
        callable(tag)
    }
}

fn active(src: &[u8], file: &SourceFile, path: &Stack, word: Key, static_blocks: bool) -> bool {
    let mut i = 0;
    while i < path.depth() {
        if let Some(frame) = path.ancestor(i)
            && let Some(info) = header(file, frame.parent)
        {
            if label_boundary(info.tag, static_blocks) {
                return false;
            }
            if labeled(info.tag) && same(src, file, frame.parent, Some(word)) {
                return true;
            }
        }
        i += 1;
    }
    false
}

pub(crate) fn duplicate_in_scope(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
    static_blocks: bool,
) -> Option<Span> {
    if let Some(info) = header(file, node)
        && labeled(info.tag)
        && !info.flags.ambient
        && let Some(word) = key(src, file, node)
        && active(src, file, path, word, static_blocks)
        && let Some(word_info) = roles::read(file, node, 34)
    {
        return Some(word_info.span);
    }
    None
}

pub(super) fn duplicate(src: &[u8], file: &SourceFile, node: Handle, path: &Stack) -> Option<Span> {
    duplicate_in_scope(src, file, node, path, false)
}

fn jump(tag: Tag) -> bool {
    matches!(tag, Tag::ContinueStatement | Tag::BreakStatement)
}

fn continuing(tag: Tag) -> bool {
    matches!(tag, Tag::ContinueStatement)
}

fn find(src: &[u8], file: &SourceFile, node: Handle, path: &Stack, info: &Header) -> Option<Fault> {
    if jump(info.tag) && !info.flags.ambient {
        let continuing = continuing(info.tag);
        let label = key(src, file, node);
        return target(
            src,
            file,
            path,
            Query {
                continuing,
                label,
                iteration: false,
            },
        );
    }
    None
}

pub struct Slots {
    pub unbound_break: Option<Span>,
    pub unbound_continue: Option<Span>,
    pub crossing: Option<Span>,
    pub break_target: Option<Span>,
    pub continue_target: Option<Span>,
}

fn slots(fault: Option<Fault>, span: Span) -> Slots {
    let mut out = Slots {
        unbound_break: None,
        unbound_continue: None,
        crossing: None,
        break_target: None,
        continue_target: None,
    };
    match fault {
        Some(Fault::UnboundBreak) => out.unbound_break = Some(span),
        Some(Fault::UnboundContinue) => out.unbound_continue = Some(span),
        Some(Fault::CrossFunction) => out.crossing = Some(span),
        Some(Fault::BreakTarget) => out.break_target = Some(span),
        Some(Fault::ContinueTarget) => out.continue_target = Some(span),
        None => (),
    }
    out
}

pub(super) fn collect(src: &[u8], file: &SourceFile, node: Handle, path: &Stack) -> Slots {
    if let Some(info) = header(file, node) {
        let fault = find(src, file, node, path, &info);
        return slots(fault, info.span);
    }
    slots(None, Span { start: 0, stop: 0 })
}

#[cfg(test)]
#[path = "../../tests/unit/check/jump_tests.rs"]
mod tests;
