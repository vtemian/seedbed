use super::predicate_walk::binding;
use super::receiver_check::placed;
use super::reserved_type_name::decoded;
use super::signatures::has;
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Key, present_equal};
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Tag, child, header};
use crate::parser::full::roles::{locate, read};
use crate::text::Span;

pub(super) mod marks;

#[derive(Clone, Copy)]
enum State {
    Looking(bool),
    Clear,
    Rest(Span, bool),
}

fn stop(span: Span, state: State) -> Option<Issue> {
    match state {
        State::Looking(true) => Some(marks::emit_binding(span)),
        State::Looking(false) => Some(marks::emit_missing(span)),
        State::Clear | State::Rest(_, false) => None,
        State::Rest(_, true) => Some(marks::emit_rest(span)),
    }
}

fn direct(src: &[u8], file: &SourceFile, key: Key, param: Handle) -> bool {
    if let Some(info) = read(file, param, 4) {
        return present_equal(src, Some(key), decoded(src, &info));
    }
    false
}

fn advance(src: &[u8], file: &SourceFile, key: Key, state: State, param: Handle) -> State {
    match state {
        State::Clear => State::Clear,
        State::Rest(span, _) => {
            if let Some(info) = header(file, param) {
                return State::Rest(span, placed(info.span, span));
            }
            State::Clear
        }
        State::Looking(bound) => {
            if direct(src, file, key, param) {
                if has(file, param, 3)
                    && let Some(info) = header(file, param)
                {
                    return State::Rest(info.span, true);
                }
                return State::Clear;
            }
            State::Looking(bound || binding(src, file, key, param))
        }
    }
}

fn resolve(src: &[u8], file: &SourceFile, key: Key, owner: Handle) -> State {
    let mut state = State::Looking(false);
    if let Some(slot) = locate(file, owner, 20) {
        let mut i = 0;
        while let Some(param) = child(file, owner, slot, i) {
            state = advance(src, file, key, state, param);
            i += 1;
        }
    }
    state
}

fn subject(src: &[u8], file: &SourceFile, node: Handle, owner: Handle) -> Option<Issue> {
    if let Some(info) = read(file, node, 71)
        && let Some(key) = decoded(src, &info)
    {
        return stop(info.span, resolve(src, file, key, owner));
    }
    None
}

fn valid_owner(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::ArrowFunction
            | Tag::CallSignature
            | Tag::FunctionDeclaration
            | Tag::FunctionExpression
            | Tag::FunctionType
            | Tag::MethodDeclaration
            | Tag::MethodSignature
    )
}

fn predicate(tag: Tag) -> bool {
    matches!(tag, Tag::TypePredicate)
}

pub(crate) fn check_predicate_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && predicate(info.tag)
        && let Some(a) = path.ancestor(0)
        && let Some(owner) = header(file, a.parent)
    {
        if a.role.0 != 6 || !valid_owner(owner.tag) {
            return Some(marks::emit_placement(info.span));
        }
        return subject(src, file, node, a.parent);
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/predicate_check_tests.rs"]
mod tests;
