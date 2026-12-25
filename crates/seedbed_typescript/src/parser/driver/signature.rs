use super::cursor;
use super::{Frame, Reply, SignatureFrame, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::parser::terminator::{Terminator, read_type_member_terminator};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};
use alloc::boxed::Box;

pub(super) enum Owner {
    Call,
    Construct,
    Method(NodeId, Option<NodeId>),
}

pub(super) struct Lead {
    q: Request,
    owner: Owner,
    start: usize,
    saved: usize,
}

pub(super) struct Head {
    lead: Lead,
    types: Option<Items>,
    start: usize,
}

pub(super) struct Tail {
    head: Head,
    parameters: Items,
    start: usize,
    pos: usize,
}

pub(super) enum Phase {
    Types(Lead),
    Parameters(Head),
    Result(Tail),
}

pub(super) fn ahead(kind: TokenKind) -> bool {
    kind == TokenKind::LeftParen || kind == TokenKind::Less
}

pub(super) fn stop(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
) -> Result<usize, ParseError> {
    let next = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    match read_type_member_terminator(src, state, q) {
        Ok(Terminator::Written(span)) => Ok(span.stop),
        Ok(Terminator::Inserted(pos, _)) => Ok(pos),
        Err(ParseError::Miss) => {
            if q.context.type_probe {
                Ok(q.pos)
            } else {
                Err(ParseError::SyntaxError {
                    offset: next.span.start,
                })
            }
        }
        Err(e) => Err(e),
    }
}

fn complete(state: &mut Parser, tail: Tail, ty: Option<NodeId>, end: usize) -> Step {
    let kind = match tail.head.lead.owner {
        Owner::Call => Kind::CallSignature(tail.head.types, tail.parameters, ty),
        Owner::Construct => Kind::ConstructSignature(tail.head.types, tail.parameters, ty),
        Owner::Method(key, question) => {
            Kind::MethodSignature(key, question, tail.head.types, tail.parameters, ty)
        }
    };
    publish(
        state,
        Node {
            span: Span {
                start: tail.start,
                stop: end,
            },
            context: tail.head.lead.q.context,
            kind,
        },
    )
}

fn finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    tail: Tail,
    ty: Option<NodeId>,
    pos: usize,
) -> Step {
    let q = Request {
        pos,
        ..tail.head.lead.q
    };
    match stop(src, state, q) {
        Ok(end) => complete(state, tail, ty, end),
        Err(e) => failed(e),
    }
}

fn after_result(src: Input<'_, '_>, state: &mut Parser, tail: Tail, reply: Reply) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => finish(src, state, tail, Some(item.node.id), item.stop),
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = tail.pos;
            finish(src, state, tail, None, pos)
        }
        Err(StageError::Pending(target)) => pending(state, tail.head.lead.saved, target),
        other => Step::Done(other),
    }
}

fn result(src: Input<'_, '_>, state: &Parser, tail: Tail) -> Step {
    let next = match scan(src, tail.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let q = tail.head.lead.q;
    if !q.context.type_probe && next.kind == TokenKind::Arrow {
        return failed(ParseError::SyntaxError {
            offset: next.span.start,
        });
    }
    Step::Call(
        Rule::Node(NodeRule::SignatureReturn),
        Request { pos: tail.pos, ..q },
        Frame::Signatures(Box::new(SignatureFrame::Signature(Phase::Result(tail)))),
    )
}

fn after_parameters(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, parameters)) => {
            let start = if matches!(head.lead.owner, Owner::Call) && head.types.is_none() {
                span.start
            } else {
                head.start
            };
            result(
                src,
                state,
                Tail {
                    head,
                    parameters,
                    start,
                    pos: span.stop,
                },
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.lead.q.pos,
        }),
        Err(StageError::Pending(target)) => pending(state, head.lead.saved, target),
        other => Step::Done(other),
    }
}

fn parameters(src: Input<'_, '_>, state: &Parser, head: Head, pos: usize) -> Step {
    let next = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind != TokenKind::LeftParen {
        return failed(ParseError::SyntaxError {
            offset: next.span.start,
        });
    }
    let q = head.lead.q;
    let context = Context {
        yield_context: false,
        await_context: false,
        parameter_outer_await: q.context.await_context,
        allow_arrow_return: true,
        declaration_export: None,
        async_modifier: false,
        ..q.context
    };
    Step::Call(
        Rule::Delimited(DelimitedRule::ParameterList),
        Request { pos, context, ..q },
        Frame::Signatures(Box::new(SignatureFrame::Signature(Phase::Parameters(head)))),
    )
}

fn after_types(src: Input<'_, '_>, state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, types)) => {
            let start = if matches!(lead.owner, Owner::Call) {
                span.start
            } else {
                lead.start
            };
            parameters(
                src,
                state,
                Head {
                    lead,
                    types: Some(types),
                    start,
                },
                span.stop,
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = lead.q.pos;
            let start = lead.start;
            parameters(
                src,
                state,
                Head {
                    lead,
                    types: None,
                    start,
                },
                pos,
            )
        }
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Types(lead) => after_types(src, state, lead, reply),
        Phase::Parameters(head) => after_parameters(src, state, head, reply),
        Phase::Result(tail) => after_result(src, state, tail, reply),
    }
}

pub(super) fn tail(_state: &Parser, q: Request, owner: Owner, start: usize, saved: usize) -> Step {
    let lead = Lead {
        q,
        owner,
        start,
        saved,
    };
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeParameters),
        q,
        Frame::Signatures(Box::new(SignatureFrame::Signature(Phase::Types(lead)))),
    )
}

fn construct(src: Input<'_, '_>, state: &mut Parser, q: Request, kw: Token) -> Step {
    let Ok(next) = scan(src, kw.span.stop, Goal::Normal, state.mode) else {
        return failed(ParseError::Miss);
    };
    if !ahead(next.kind) {
        return failed(ParseError::Miss);
    }
    if invalid_escape(q.context, kw.flags) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let saved = state.log.checkpoint();
    let start = kw.span.start;
    let child = Request {
        pos: kw.span.stop,
        ..q
    };
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    tail(state, child, Owner::Construct, start, saved)
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let first = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if ahead(first.kind) {
        return tail(state, q, Owner::Call, q.pos, state.log.checkpoint());
    }
    if first.kind == TokenKind::KwNew {
        return construct(src, state, q, first);
    }
    failed(ParseError::Miss)
}
