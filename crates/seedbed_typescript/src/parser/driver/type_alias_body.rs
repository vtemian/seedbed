use super::{Frame, Step, failed};
use crate::error::ParseError;
use crate::parser::dispatch::Value;
use crate::parser::full::{Kind, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::token::{Goal, TokenKind};

fn fallback(q: Request) -> Step {
    Step::Call(Rule::Node(NodeRule::Type), q, Frame::Forward)
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let first = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if first.kind != TokenKind::KwIntrinsic {
        return fallback(q);
    }
    let next = match scan(src, first.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::Dot {
        return fallback(q);
    }
    if invalid_escape(q.context, first.flags) {
        return failed(ParseError::SyntaxError {
            offset: first.span.start,
        });
    }
    match record(state, q.context, first, Kind::IntrinsicKeyword) {
        Ok(value) => Step::Done(Ok(Value::Node(value))),
        Err(e) => failed(e),
    }
}
