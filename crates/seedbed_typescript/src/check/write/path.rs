use super::{Test, site, symbol, writes};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Frame, Stack};
use crate::parser::full::check_view::{Tag, header};

enum Route {
    Binary,
    Unary,
    Loop,
    Skip,
    Spread,
    Shorthand,
    Property,
    Stop,
}

fn route(t: Tag) -> Route {
    match t {
        Tag::BinaryExpression => Route::Binary,
        Tag::PrefixUnaryExpression | Tag::PostfixUnaryExpression => Route::Unary,
        Tag::ForInStatement | Tag::ForOfStatement => Route::Loop,
        Tag::ArrayLiteralExpression
        | Tag::ParenthesizedExpression
        | Tag::SpreadElement
        | Tag::NonNullExpression => Route::Skip,
        Tag::SpreadAssignment => Route::Spread,
        Tag::ShorthandPropertyAssignment => Route::Shorthand,
        Tag::PropertyAssignment => Route::Property,
        _ => Route::Stop,
    }
}

enum Step {
    Answer(bool),
    Next(bool),
}

fn action(file: &SourceFile, frame: Frame, tag: Tag) -> Step {
    match route(tag) {
        Route::Binary => {
            Step::Answer(site::role(frame.role, 72) && symbol(file, frame.parent, Test::Any))
        }
        Route::Unary => Step::Answer(writes(file, frame.parent, tag)),
        Route::Loop => Step::Answer(site::role(frame.role, 7)),
        Route::Skip => Step::Next(false),
        Route::Spread => Step::Next(true),
        Route::Shorthand => {
            if site::role(frame.role, 4) {
                Step::Next(true)
            } else {
                Step::Answer(false)
            }
        }
        Route::Property => {
            if site::role(frame.role, 4) {
                Step::Answer(false)
            } else {
                Step::Next(true)
            }
        }
        Route::Stop => Step::Answer(false),
    }
}

fn object(tag: Tag) -> bool {
    matches!(tag, Tag::ObjectLiteralExpression)
}

pub(super) fn assigned(file: &SourceFile, stack: &Stack) -> bool {
    let mut i = 0;
    let mut need_object = false;
    while i < stack.depth() {
        let Some(frame) = stack.ancestor(i) else {
            return false;
        };
        let Some(parent) = header(file, frame.parent) else {
            return false;
        };
        if need_object {
            if !object(parent.tag) {
                return false;
            }
            need_object = false;
        } else {
            match action(file, frame, parent.tag) {
                Step::Answer(answer) => return answer,
                Step::Next(next) => need_object = next,
            }
        }
        i += 1;
    }
    false
}
