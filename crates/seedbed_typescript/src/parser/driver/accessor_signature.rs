use super::{
    Frame, Reply, SignatureFrame, Step, cursor, failed, member_look, pending, publish, signature,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};
use alloc::boxed::Box;

pub(super) struct Lead {
    q: Request,
    saved: usize,
    keyword: Span,
    getter: bool,
}

pub(super) struct Key {
    lead: Lead,
    id: NodeId,
    stop: usize,
}

pub(super) struct Head {
    key: Key,
    types: Option<Items>,
}

pub(super) struct Tail {
    head: Head,
    parameters: Items,
    pos: usize,
}

pub(super) enum Phase {
    Name(Lead),
    Types(Key),
    Parameters(Head),
    Result(Tail),
    Body(Tail, Option<NodeId>, usize),
}

fn emit(
    state: &mut Parser,
    tail: Tail,
    ty: Option<NodeId>,
    body: Option<NodeId>,
    stop: usize,
) -> Step {
    let key = tail.head.key;
    let kind = if key.lead.getter {
        Kind::GetAccessor(key.id, tail.head.types, tail.parameters, ty, body)
    } else {
        Kind::SetAccessor(key.id, tail.head.types, tail.parameters, ty, body)
    };
    publish(
        state,
        Node {
            span: Span {
                start: key.lead.keyword.start,
                stop,
            },
            context: key.lead.q.context,
            kind,
        },
    )
}

fn after_body(
    state: &mut Parser,
    tail: Tail,
    ty: Option<NodeId>,
    pos: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(n)) => emit(state, tail, ty, Some(n.id), n.span.stop),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError { offset: pos }),
        Err(StageError::Pending(target)) => pending(state, tail.head.key.lead.saved, target),
        other => Step::Done(other),
    }
}

fn finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    tail: Tail,
    ty: Option<NodeId>,
    pos: usize,
) -> Step {
    let t = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let q = Request {
        pos,
        ..tail.head.key.lead.q
    };
    if t.kind == TokenKind::LeftBrace {
        let context = Context {
            yield_context: false,
            await_context: false,
            allow_arrow_return: true,
            declaration_export: None,
            async_modifier: false,
            decorator: false,
            ..q.context
        };
        return Step::Call(
            Rule::Node(NodeRule::FunctionBody),
            Request { context, ..q },
            Frame::Signatures(Box::new(SignatureFrame::Accessor(Phase::Body(
                tail, ty, pos,
            )))),
        );
    }
    match signature::stop(src, state, q) {
        Ok(end) => emit(state, tail, ty, None, end),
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
        Err(StageError::Pending(target)) => pending(state, tail.head.key.lead.saved, target),
        other => Step::Done(other),
    }
}

fn result(src: Input<'_, '_>, state: &mut Parser, tail: Tail) -> Step {
    let t = match scan(src, tail.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let pos = tail.pos;
    if t.kind != TokenKind::Colon {
        return finish(src, state, tail, None, pos);
    }
    let child = Request {
        pos,
        ..tail.head.key.lead.q
    };
    Step::Call(
        Rule::Node(NodeRule::SignatureReturn),
        child,
        Frame::Signatures(Box::new(SignatureFrame::Accessor(Phase::Result(tail)))),
    )
}

fn after_parameters(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, parameters)) => result(
            src,
            state,
            Tail {
                head,
                parameters,
                pos: span.stop,
            },
        ),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.key.lead.keyword.stop,
        }),
        Err(StageError::Pending(target)) => pending(state, head.key.lead.saved, target),
        other => Step::Done(other),
    }
}

fn parameters(src: Input<'_, '_>, mode: Mode, head: Head, pos: usize) -> Step {
    let t = match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind != TokenKind::LeftParen {
        return failed(ParseError::SyntaxError {
            offset: t.span.start,
        });
    }
    let q = head.key.lead.q;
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
        Frame::Signatures(Box::new(SignatureFrame::Accessor(Phase::Parameters(head)))),
    )
}

fn after_types(src: Input<'_, '_>, state: &mut Parser, key: Key, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, types)) => parameters(
            src,
            state.mode,
            Head {
                key,
                types: Some(types),
            },
            span.stop,
        ),
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = key.stop;
            parameters(src, state.mode, Head { key, types: None }, pos)
        }
        Err(StageError::Pending(target)) => pending(state, key.lead.saved, target),
        other => Step::Done(other),
    }
}

fn after_name(state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(n)) => {
            let stop = n.span.stop;
            let q = Request {
                pos: stop,
                ..lead.q
            };
            let key = Key {
                lead,
                id: n.id,
                stop,
            };
            Step::Call(
                Rule::Delimited(DelimitedRule::TypeParameters),
                q,
                Frame::Signatures(Box::new(SignatureFrame::Accessor(Phase::Types(key)))),
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: lead.keyword.stop,
        }),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Name(lead) => after_name(state, lead, reply),
        Phase::Types(key) => after_types(src, state, key, reply),
        Phase::Parameters(head) => after_parameters(src, state, head, reply),
        Phase::Result(tail) => after_result(src, state, tail, reply),
        Phase::Body(tail, ty, pos) => after_body(state, tail, ty, pos, reply),
    }
}

pub(super) fn name_ahead(kind: TokenKind) -> bool {
    kind == TokenKind::LeftBracket || member_look::literal(kind)
}

fn keyword(src: Input<'_, '_>, state: &mut Parser, q: Request, kw: Token, getter: bool) -> Step {
    let Ok(next) = scan(src, kw.span.stop, Goal::Normal, state.mode) else {
        return failed(ParseError::Miss);
    };
    if !name_ahead(next.kind) {
        return failed(ParseError::Miss);
    }
    if invalid_escape(q.context, kw.flags) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let lead = Lead {
        q,
        saved: state.log.checkpoint(),
        keyword: kw.span,
        getter,
    };
    let child = Request {
        pos: kw.span.stop,
        ..q
    };
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::PropertyName),
        child,
        Frame::Signatures(Box::new(SignatureFrame::Accessor(Phase::Name(lead)))),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let Ok(kw) = scan(src, q.pos, Goal::Normal, state.mode) else {
        return failed(ParseError::Miss);
    };
    if kw.kind == TokenKind::KwGet {
        return keyword(src, state, q, kw, true);
    }
    if kw.kind == TokenKind::KwSet {
        return keyword(src, state, q, kw, false);
    }
    failed(ParseError::Miss)
}
