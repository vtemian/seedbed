use super::{Frame, Reply, Step, TypeFrame, failed, list, pending, type_ahead, type_close};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};

fn named(kind: TokenKind) -> bool {
    kind == TokenKind::KwThis || kind == TokenKind::KwNew
}

fn starts(src: Input<'_>, mode: Mode, ctx: Context, item: &Token) -> bool {
    if item.kind == TokenKind::RightParen {
        return false;
    }
    if item.kind == TokenKind::LeftParen {
        return type_ahead::ahead(src, mode, ctx, item);
    }
    type_ahead::starts(src, mode, ctx, item, true)
}

fn typed(q: Request) -> Step {
    Step::Call(Rule::Node(NodeRule::JsdocParameterType), q, Frame::Forward)
}

pub(super) fn parameter(src: Input<'_>, mode: Mode, q: Request) -> Step {
    let item = match scan(src, q.pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if named(item.kind) {
        let colon = match scan(src, item.span.stop, Goal::Normal, mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if colon.kind != TokenKind::Colon {
            return failed(ParseError::SyntaxError {
                offset: colon.span.start,
            });
        }
        return typed(Request {
            pos: colon.span.stop,
            ..q
        });
    }
    if starts(src, mode, q.context, &item) {
        typed(q)
    } else {
        failed(ParseError::Miss)
    }
}

pub(super) fn parameters(src: Input<'_>, state: &mut Parser, q: Request) -> Step {
    let left = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftParen {
        return failed(ParseError::Miss);
    }
    let head = list::begin(state.log.checkpoint(), q, left.span);
    let entry = Request {
        pos: left.span.stop,
        depth: q.depth,
        context: Context {
            yield_context: false,
            await_context: false,
            ..q.context
        },
    };
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::JsdocParameter),
        entry,
        Frame::Types(TypeFrame::DocList(head)),
    )
}

fn close(src: Input<'_>, state: &mut Parser, head: list::Head) -> Step {
    let stop = match type_close::read(
        src,
        state,
        head.items.span.stop,
        TokenKind::RightParen,
        head.context.type_probe,
    ) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    let span = Span {
        start: head.start,
        stop,
    };
    Step::Done(Ok(Value::Delimited(span, head.items)))
}

pub(super) fn after_item(
    src: Input<'_>,
    state: &mut Parser,
    head: list::Head,
    reply: Reply,
) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => close(src, state, head),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}
