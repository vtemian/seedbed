use super::{Frame, Reply, SignatureFrame, Step, cursor, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, FunctionFields, Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::full::{ObjectBody, ObjectField};
use crate::parser::jump;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use alloc::boxed::Box;

pub(super) enum Owner {
    Declaration(Option<Span>, Option<NodeId>),
    Expression(usize, Option<Span>, Option<Span>, Option<NodeId>),
    Constructor,
    Accessor(bool, Option<Items>, NodeId),
    Method(
        Option<Items>,
        Option<Span>,
        NodeId,
        Option<Span>,
        Option<Span>,
    ),
}

pub(super) struct Key {
    pub(super) q: Request,
    pub(super) saved: usize,
    pub(super) start: usize,
    pub(super) anchor: usize,
    pub(super) is_async: bool,
    pub(super) generator: bool,
    pub(super) owner: Owner,
}

pub(super) struct Head {
    key: Key,
    types: Option<Items>,
    context: Context,
    anchor: usize,
}

pub(super) struct Tail {
    head: Head,
    parameters: Items,
    pos: usize,
}

pub(super) enum Phase {
    Types(Key),
    Parameters(Head),
    Result(Tail),
    Body(Tail, Option<NodeId>, usize),
}

fn expression(owner: &Owner) -> bool {
    matches!(owner, Owner::Expression(..))
}

fn emit(
    state: &mut Parser,
    tail: Tail,
    result: Option<NodeId>,
    body: Option<NodeId>,
    stop: usize,
) -> Step {
    let key = tail.head.key;
    let kind = match key.owner {
        Owner::Declaration(star, name) => Kind::FunctionDeclaration(
            FunctionFields {
                star,
                name,
                types: tail.head.types,
                parameters: tail.parameters,
                result,
            },
            body,
        ),
        Owner::Constructor => Kind::Constructor(ObjectBody {
            types: tail.head.types,
            parameters: tail.parameters,
            result,
            body,
        }),
        Owner::Accessor(getter, mods, key) => {
            let tail_fields = ObjectBody {
                types: tail.head.types,
                parameters: tail.parameters,
                result,
                body,
            };
            if getter {
                Kind::ValueGetter(mods, key, tail_fields)
            } else {
                Kind::ValueSetter(mods, key, tail_fields)
            }
        }
        Owner::Method(mods, star, key, question, bang) => Kind::MethodDeclaration(
            mods,
            star,
            ObjectField {
                name: key,
                question,
                bang,
            },
            ObjectBody {
                types: tail.head.types,
                parameters: tail.parameters,
                result,
                body,
            },
        ),
        Owner::Expression(pos, modifier, star, name) => {
            let Some(block) = body else {
                return failed(ParseError::SyntaxError { offset: key.anchor });
            };
            Kind::FunctionExpression(
                pos,
                modifier,
                FunctionFields {
                    star,
                    name,
                    types: tail.head.types,
                    parameters: tail.parameters,
                    result,
                },
                block,
            )
        }
    };
    publish(
        state,
        Node {
            span: Span {
                start: key.start,
                stop,
            },
            context: key.q.context,
            kind,
        },
    )
}

fn after_body(
    src: Input<'_, '_>,
    state: &mut Parser,
    tail: Tail,
    annotation: (Option<NodeId>, usize),
    reply: Reply,
) -> Step {
    let (ty, pos) = annotation;
    match reply {
        Ok(Value::Node(n)) => emit(state, tail, ty, Some(n.id), n.span.stop),
        Err(StageError::Parse(ParseError::Miss)) => {
            if expression(&tail.head.key.owner) {
                return failed(ParseError::SyntaxError {
                    offset: tail.head.anchor,
                });
            }
            let q = Request {
                pos,
                context: tail.head.context,
                ..tail.head.key.q
            };
            match jump::read_checked_stop(src, state, q) {
                Ok(stop) => emit(state, tail, ty, None, stop),
                Err(e) => failed(e),
            }
        }
        Err(StageError::Pending(target)) => pending(state, tail.head.key.saved, target),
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
    if expression(&tail.head.key.owner) {
        let t = match scan(src, pos, Goal::Normal, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if t.kind != TokenKind::LeftBrace {
            return failed(ParseError::SyntaxError {
                offset: t.span.start,
            });
        }
    }
    body(tail, ty, pos)
}

fn body(tail: Tail, ty: Option<NodeId>, pos: usize) -> Step {
    let context = Context {
        yield_context: tail.head.key.generator,
        await_context: tail.head.key.is_async,
        allow_arrow_return: true,
        decorator: false,
        declaration_export: None,
        async_modifier: false,
        ..tail.head.context
    };
    Step::Call(
        Rule::Node(NodeRule::FunctionBody),
        Request {
            pos,
            context,
            ..tail.head.key.q
        },
        Frame::Signatures(Box::new(SignatureFrame::Function(Phase::Body(
            tail, ty, pos,
        )))),
    )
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
        Err(StageError::Pending(target)) => pending(state, tail.head.key.saved, target),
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
        context: tail.head.context,
        ..tail.head.key.q
    };
    Step::Call(
        Rule::Node(NodeRule::SignatureReturn),
        child,
        Frame::Signatures(Box::new(SignatureFrame::Function(Phase::Result(tail)))),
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
            offset: head.anchor,
        }),
        Err(StageError::Pending(target)) => pending(state, head.key.saved, target),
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
    let q = head.key.q;
    let context = Context {
        yield_context: head.key.generator,
        await_context: head.key.is_async,
        parameter_outer_await: head.context.await_context,
        allow_arrow_return: true,
        declaration_export: None,
        async_modifier: false,
        ..head.context
    };
    Step::Call(
        Rule::Delimited(DelimitedRule::ParameterList),
        Request { pos, context, ..q },
        Frame::Signatures(Box::new(SignatureFrame::Function(Phase::Parameters(head)))),
    )
}

fn make_head(key: Key, types: Option<Items>, pos: usize) -> Head {
    let exported =
        matches!(key.owner, Owner::Declaration(..)) && key.q.context.declaration_export.is_some();
    let mut context = inner(key.q.context, expression(&key.owner));
    if exported {
        context.await_context = true;
    }
    let anchor = if exported { pos } else { key.anchor };
    Head {
        key,
        types,
        context,
        anchor,
    }
}

fn after_types(src: Input<'_, '_>, state: &mut Parser, key: Key, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, types)) => parameters(
            src,
            state.mode,
            make_head(key, Some(types), span.stop),
            span.stop,
        ),
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = key.q.pos;
            parameters(src, state.mode, make_head(key, None, pos), pos)
        }
        Err(StageError::Pending(target)) => pending(state, key.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn inner(context: Context, expression: bool) -> Context {
    if expression {
        Context {
            decorator: false,
            allow_arrow_return: true,
            ..context
        }
    } else {
        context
    }
}

pub(super) fn types(key: Key) -> Step {
    let q = Request {
        context: inner(key.q.context, expression(&key.owner)),
        ..key.q
    };
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeParameters),
        q,
        Frame::Signatures(Box::new(SignatureFrame::Function(Phase::Types(key)))),
    )
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Types(key) => after_types(src, state, key, reply),
        Phase::Parameters(head) => after_parameters(src, state, head, reply),
        Phase::Result(tail) => after_result(src, state, tail, reply),
        Phase::Body(tail, ty, pos) => after_body(src, state, tail, (ty, pos), reply),
    }
}
