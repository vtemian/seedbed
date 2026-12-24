use super::signatures::{has, identifier_tag};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{Tag, header};
use crate::parser::full::roles::{first, read};

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Entity,
    Decorator,
    Receiver,
}

enum Route {
    Leaf,
    Wrapper,
    Property,
    Call,
    Other,
}

fn route(tag: Tag) -> Route {
    if identifier_tag(tag) {
        return Route::Leaf;
    }
    if matches!(
        tag,
        Tag::NonNullExpression | Tag::ExpressionWithTypeArguments
    ) {
        return Route::Wrapper;
    }
    if matches!(tag, Tag::PropertyAccessExpression) {
        return Route::Property;
    }
    if matches!(tag, Tag::CallExpression) {
        return Route::Call;
    }
    Route::Other
}

enum Action {
    Done(bool),
    Next(Mode),
}

fn act(file: &SourceFile, node: Handle, mode: Mode, tag: Tag) -> Action {
    match (route(tag), mode) {
        (Route::Leaf, Mode::Entity | Mode::Decorator | Mode::Receiver) => Action::Done(true),
        (Route::Wrapper | Route::Call, Mode::Entity)
        | (Route::Call, Mode::Receiver)
        | (Route::Other, Mode::Entity | Mode::Decorator | Mode::Receiver) => Action::Done(false),
        (Route::Wrapper, Mode::Decorator | Mode::Receiver) => Action::Next(mode),
        (Route::Property, Mode::Entity) => {
            if let Some(key) = read(file, node, 4)
                && identifier_tag(key.tag)
            {
                return Action::Next(Mode::Entity);
            }
            Action::Done(false)
        }
        (Route::Property, Mode::Decorator | Mode::Receiver) | (Route::Call, Mode::Decorator) => {
            if has(file, node, 11) {
                return Action::Done(false);
            }
            Action::Next(Mode::Receiver)
        }
    }
}

pub(super) fn valid(file: &SourceFile, mut node: Handle, mut mode: Mode) -> bool {
    loop {
        let Some(info) = header(file, node) else {
            return false;
        };
        mode = match act(file, node, mode, info.tag) {
            Action::Done(answer) => return answer,
            Action::Next(next) => next,
        };
        let Some(base) = first(file, node, 10) else {
            return false;
        };
        node = base;
    }
}
