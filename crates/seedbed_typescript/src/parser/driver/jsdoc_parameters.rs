use super::{Frame, Reply, Step, TypeFrame, cursor, failed, list, pending, type_ahead, type_close};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Lead {
    saved: usize,
    q: Request,
    name: Option<Parsed>,
}

fn named(kind: TokenKind) -> bool {
    kind == TokenKind::KwThis || kind == TokenKind::KwNew
}

fn starts(src: Input<'_, '_>, mode: Mode, ctx: Context, item: &Token) -> bool {
    if item.kind == TokenKind::RightParen {
        return false;
    }
    if item.kind == TokenKind::LeftParen {
        return type_ahead::ahead(src, mode, ctx, item);
    }
    type_ahead::starts(src, mode, ctx, item, true)
}

fn typed(lead: Lead, pos: usize) -> Step {
    Step::Call(
        Rule::Node(NodeRule::JsdocParameterType),
        Request { pos, ..lead.q },
        Frame::Types(Box::new(TypeFrame::DocParameter(lead))),
    )
}

pub(super) fn parameter(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let item = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let saved = state.log.checkpoint();
    if named(item.kind) {
        let colon = match scan(src, item.span.stop, Goal::Normal, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if colon.kind != TokenKind::Colon {
            return failed(ParseError::SyntaxError {
                offset: colon.span.start,
            });
        }
        let name = match record(state, q.context, item, Kind::Identifier) {
            Ok(n) => Some(n),
            Err(e) => return failed(e),
        };
        let pos = colon.span.stop;
        if let Err(e) = state.log.push(colon) {
            return failed(e);
        }
        return typed(Lead { saved, q, name }, pos);
    }
    if starts(src, state.mode, q.context, &item) {
        typed(
            Lead {
                saved,
                q,
                name: None,
            },
            q.pos,
        )
    } else {
        failed(ParseError::Miss)
    }
}

pub(super) fn after_typed(state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(value) => {
            let Some(ty) = cursor::unpack(&value) else {
                return Step::Done(Ok(value));
            };
            let (start, name) = match lead.name {
                Some(n) => (n.span.start, Some(n.id)),
                None => (ty.node.span.start, None),
            };
            cursor::publish(
                state,
                Node {
                    span: Span {
                        start,
                        stop: ty.node.span.stop,
                    },
                    context: lead.q.context,
                    kind: Kind::JsDocParameter(name, ty.node.id),
                },
                ty.stop,
            )
        }
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => match lead.name {
            Some(n) => failed(ParseError::SyntaxError {
                offset: n.span.stop,
            }),
            None => failed(ParseError::Miss),
        },
        other => Step::Done(other),
    }
}

fn request(head: list::Head) -> Step {
    let entry = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: Context {
            yield_context: false,
            await_context: false,
            ..head.context
        },
    };
    Step::Call(
        Rule::Node(NodeRule::JsdocParameter),
        entry,
        Frame::Types(Box::new(TypeFrame::DocList(head))),
    )
}

pub(super) fn parameters(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let left = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftParen {
        return failed(ParseError::Miss);
    }
    let head = list::begin(state.log.checkpoint(), q, left.span);
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    request(head)
}

fn close(src: Input<'_, '_>, state: &mut Parser, mut head: list::Head, end: usize) -> Step {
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
    head.items.span.stop = end;
    Step::Done(Ok(Value::Delimited(span, head.items)))
}

fn is_optional(state: &Parser, id: NodeId) -> bool {
    match state.node(id) {
        None => false,
        Some(child) => matches!(child.kind, Kind::JsDocOptionalType(_)),
    }
}

fn ends_optional(state: &Parser, item: Parsed) -> bool {
    if let Some(node) = state.node(item.id)
        && let Kind::JsDocParameter(_, ty) = node.kind
    {
        return is_optional(state, ty);
    }
    false
}

fn prefetch(
    src: Input<'_, '_>,
    state: &mut Parser,
    ctx: Context,
    item: cursor::Read,
) -> Result<usize, ParseError> {
    if ctx.in_jsdoc || ends_optional(state, item.node) {
        return Ok(item.stop);
    }
    let next = match scan(src, item.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::Star && next.preceding_line_break() {
        let stop = next.span.stop;
        state.log.push(next)?;
        Ok(stop)
    } else {
        Ok(item.stop)
    }
}

pub(super) fn after_item(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: list::Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => {
            let Some(item) = cursor::unpack(&value) else {
                return Step::Done(Ok(value));
            };
            let pos = match prefetch(src, state, head.context, item) {
                Ok(stop) => stop,
                Err(e) => return failed(e),
            };
            let after = match list::comma_at(src, state, head, item.node, pos) {
                Ok(next) => next,
                Err(e) => return failed(e),
            };
            if after.items.trailing_comma {
                request(after)
            } else {
                close(src, state, after, item.node.span.stop)
            }
        }
        Err(StageError::Parse(ParseError::Miss)) => {
            let end = head.items.span.stop;
            close(src, state, head, end)
        }
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}
