use super::import_token::{self, Mode};
use super::{Frame, ModuleFrame, Reply, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Kind, Node, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{ItemsRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;

#[derive(Clone, Copy)]
pub(super) struct Head {
    saved: usize,
    q: Request,
    start: usize,
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let left = match import_token::take(src, state, q.pos, TokenKind::LeftBrace, Mode::Token) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let child = Request {
        pos: left.stop,
        ..q
    };
    let head = Head {
        saved,
        q: child,
        start: left.start,
    };
    Step::Call(
        Rule::Items(ItemsRule::StatementList),
        child,
        Frame::Modules(ModuleFrame::Block(head)),
    )
}

fn finish(state: &mut Parser, head: Head, items: Items, stop: usize) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop,
            },
            context: head.q.context,
            kind: Kind::ModuleBlock(items),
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
        Ok(right) => finish(state, head, items, right.stop),
        Err(e) => failed(e),
    }
}
