use super::import_token::{self, Mode};
use super::list::{self, Head};
use super::{Frame, Reply, StatementFrame, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;

fn request(head: Head, fallback: bool) -> Step {
    let kind = if fallback {
        NodeRule::DefaultClause
    } else {
        NodeRule::CaseClause
    };
    Step::Call(
        Rule::Node(kind),
        Request {
            pos: head.items.span.stop,
            depth: head.depth,
            context: head.context,
        },
        Frame::Statements(StatementFrame::CaseList(head, fallback)),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match import_token::take(src, state, q.pos, TokenKind::LeftBrace, Mode::Token) {
        Ok(span) => request(list::begin(saved, q, span), false),
        Err(e) => failed(e),
    }
}

fn close(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let pos = head.items.span.stop;
    match import_token::take(src, state, pos, TokenKind::RightBrace, Mode::Required) {
        Err(e) => failed(e),
        Ok(span) => publish(
            state,
            Node {
                span: Span {
                    start: head.start,
                    stop: span.stop,
                },
                context: head.context,
                kind: Kind::CaseBlock(head.items),
            },
        ),
    }
}

pub(super) fn after_item(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    fallback: bool,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(item)) => request(list::append(head, item, item.span.stop, false), false),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => {
            if fallback {
                close(src, state, head)
            } else {
                request(head, true)
            }
        }
        other => Step::Done(other),
    }
}
