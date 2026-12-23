use alloc::vec::Vec;

use super::{Frame, Reply, Step, annotation, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::names;
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::rule::{DelimitedRule, ItemsRule, NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Lead {
    q: Request,
    saved: usize,
}

#[derive(Clone, Copy)]
pub(super) enum Origin {
    Function,
    Constructor(Option<NodeId>),
}

pub(super) struct Head {
    lead: Lead,
    origin: Origin,
    start: usize,
    anchor: usize,
    types: Option<Items>,
}

pub(super) struct Tail {
    head: Head,
    parameters: Items,
}

pub(super) enum Phase {
    Types(Head),
    Modifiers(Lead, usize),
    Binding(Lead, usize),
    Parameters(Head),
    Result(Tail, usize),
}

fn publish_result(state: &mut Parser, tail: Tail, result: Parsed) -> Step {
    let head = tail.head;
    let kind = match head.origin {
        Origin::Function => Kind::FunctionType {
            type_parameters: head.types,
            parameters: tail.parameters,
            result: result.id,
        },
        Origin::Constructor(modifier) => Kind::ConstructorType {
            pos: head.lead.q.pos,
            modifier,
            type_parameters: head.types,
            parameters: tail.parameters,
            result: result.id,
        },
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop: result.span.stop,
            },
            context: head.lead.q.context,
            kind,
        },
    )
}

fn probe_operand(src: &[u8], state: &mut Parser, tail: Tail, pos: usize, anchor: usize) -> Step {
    let q = tail.head.lead.q;
    let child = Request {
        pos,
        depth: q.depth,
        context: Context {
            allow_conditional_type: true,
            ..q.context
        },
    };
    let next = match scan(src, pos, Goal::TypeDelimiter, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if annotation::boundary(next.kind) {
        return match annotation::missing(state, child) {
            Step::Done(Ok(Value::Node(n))) => publish_result(state, tail, n),
            other => other,
        };
    }
    Step::Call(
        Rule::Node(NodeRule::TypeOrPredicate),
        child,
        Frame::Callable(Phase::Result(tail, anchor)),
    )
}

fn result(src: &[u8], state: &mut Parser, tail: Tail, pos: usize) -> Step {
    let t = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let q = tail.head.lead.q;
    if q.context.type_probe {
        if t.kind == TokenKind::Arrow {
            let stop = t.span.stop;
            if let Err(e) = state.log.push(t) {
                return failed(e);
            }
            return probe_operand(src, state, tail, stop, pos);
        }
        return probe_operand(src, state, tail, pos, pos);
    }
    if t.kind != TokenKind::Arrow {
        return failed(ParseError::SyntaxError {
            offset: t.span.start,
        });
    }
    let anchor = tail.head.anchor;
    Step::Call(
        Rule::Node(NodeRule::SignatureReturn),
        Request { pos, ..q },
        Frame::Callable(Phase::Result(tail, anchor)),
    )
}

fn parameters(head: Head, pos: usize) -> Step {
    let q = head.lead.q;
    let context = Context {
        yield_context: false,
        await_context: false,
        parameter_outer_await: q.context.await_context,
        allow_arrow_return: true,
        ..q.context
    };
    Step::Call(
        Rule::Delimited(DelimitedRule::ParameterList),
        Request { pos, context, ..q },
        Frame::Callable(Phase::Parameters(head)),
    )
}

fn prefixed(src: &[u8], state: &mut Parser, head: Head, pos: usize) -> Step {
    let t = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind == TokenKind::LeftParen {
        return parameters(head, pos);
    }
    if !head.lead.q.context.type_probe {
        return failed(ParseError::SyntaxError {
            offset: t.span.start,
        });
    }
    let parameters = Items {
        span: Span {
            start: pos,
            stop: pos,
        },
        values: Vec::new(),
        trailing_comma: false,
    };
    result(src, state, Tail { head, parameters }, pos)
}

fn suffix(src: &[u8], mode: Mode, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if t.kind == TokenKind::Colon
        || t.kind == TokenKind::Comma
        || t.kind == TokenKind::Question
        || t.kind == TokenKind::Equal
    {
        return true;
    }
    if t.kind != TokenKind::RightParen {
        return false;
    }
    match scan(src, t.span.stop, Goal::Normal, mode) {
        Ok(next) => next.kind == TokenKind::Arrow,
        Err(_) => false,
    }
}

fn selected(state: &mut Parser, lead: Lead, accept: bool) -> Step {
    state.log.rewind(lead.saved);
    if !accept {
        return failed(ParseError::Miss);
    }
    let pos = lead.q.pos;
    parameters(
        Head {
            lead,
            origin: Origin::Function,
            start: pos,
            anchor: pos,
            types: None,
        },
        pos,
    )
}

fn after_parameters(src: &[u8], state: &mut Parser, mut head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, ps)) => {
            if matches!(head.origin, Origin::Function) && head.types.is_none() {
                head.start = span.start;
            }
            let tail = Tail {
                head,
                parameters: ps,
            };
            result(src, state, tail, span.stop)
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.anchor,
        }),
        Err(StageError::Pending(target)) => pending(state, head.lead.saved, target),
        other => Step::Done(other),
    }
}
