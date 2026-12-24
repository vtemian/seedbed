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
    if matches!(t, Tag::BinaryExpression) {
        return Route::Binary;
    }
    if matches!(t, Tag::PrefixUnaryExpression | Tag::PostfixUnaryExpression) {
        return Route::Unary;
    }
    if matches!(t, Tag::ForInStatement | Tag::ForOfStatement) {
        return Route::Loop;
    }
    if matches!(
        t,
        Tag::ArrayLiteralExpression
            | Tag::ParenthesizedExpression
            | Tag::SpreadElement
            | Tag::NonNullExpression
    ) {
        return Route::Skip;
    }
    if matches!(t, Tag::SpreadAssignment) {
        return Route::Spread;
    }
    if matches!(t, Tag::ShorthandPropertyAssignment) {
        return Route::Shorthand;
    }
    if matches!(t, Tag::PropertyAssignment) {
        return Route::Property;
    }
    Route::Stop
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

pub(in crate::check) fn assigned(file: &SourceFile, stack: &Stack, start: usize) -> bool {
    let mut i = start;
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
