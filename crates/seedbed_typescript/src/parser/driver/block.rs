use super::import_token::{self, Mode};
use super::{Frame, Reply, StatementFrame, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{ItemsRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Head {
    saved: usize,
    q: Request,
    start: usize,
    multi: bool,
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let left = match import_token::take(src, state, q.pos, TokenKind::LeftBrace, Mode::Token) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let next = match scan(src, left.stop, Goal::Normal, state.mode) {
        Ok(next) => next,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let child = Request {
        pos: left.stop,
        ..q
    };
    let head = Head {
        saved,
        q: child,
        start: left.start,
        multi: next.preceding_line_break(),
    };
    Step::Call(
        Rule::Items(ItemsRule::StatementList),
        child,
        Frame::Statements(StatementFrame::Block(head)),
    )
}

fn finish(src: Input<'_, '_>, state: &mut Parser, head: Head, items: Items, stop: usize) -> Step {
    let next = match scan(src, stop, Goal::Normal, state.mode) {
        Ok(next) => next,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::Equal {
        return failed(ParseError::SyntaxError {
            offset: next.span.start,
        });
    }
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop,
            },
            context: head.q.context,
            kind: Kind::Block(items, head.multi),
        },
    )
}

pub(super) fn after_list(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    let items = match reply {
        Ok(Value::Items(items)) => items,
        Err(StageError::Parse(ParseError::Miss)) => {
            return failed(ParseError::SyntaxError { offset: head.q.pos });
        }
        Err(StageError::Pending(target)) => return pending(state, head.saved, target),
        other => return Step::Done(other),
    };
    let pos = items.span.stop;
    match import_token::take(src, state, pos, TokenKind::RightBrace, Mode::Required) {
        Ok(right) => finish(src, state, head, items, right.stop),
        Err(e) => failed(e),
    }
}
