use super::function_signature::{self, Key, Owner};
use super::{ClassFrame, Frame, Reply, Step, constructor_word, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};
use alloc::boxed::Box;

pub(super) struct Static {
    q: Request,
    saved: usize,
    span: Span,
}

pub(super) fn block(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let Ok(kw) = scan(src, q.pos, Goal::Normal, state.mode) else {
        return failed(ParseError::Miss);
    };
    if kw.kind != TokenKind::KwStatic {
        return failed(ParseError::Miss);
    }
    let Ok(next) = scan(src, kw.span.stop, Goal::Normal, state.mode) else {
        return failed(ParseError::Miss);
    };
    if next.kind != TokenKind::LeftBrace {
        return failed(ParseError::Miss);
    }
    if invalid_escape(q.context, kw.flags) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let saved = state.log.checkpoint();
    let span = kw.span;
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    let mut child = q;
    child.pos = span.stop;
    child.context.yield_context = false;
    child.context.await_context = true;
    Step::Call(
        Rule::Node(NodeRule::Block),
        child,
        Frame::Classes(Box::new(ClassFrame::Static(Static { q, saved, span }))),
    )
}

pub(super) fn after_block(state: &mut Parser, head: &Static, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(n)) => publish(
            state,
            Node {
                span: Span {
                    start: head.span.start,
                    stop: n.span.stop,
                },
                context: head.q.context,
                kind: Kind::ClassStaticBlockDeclaration(n.id),
            },
        ),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.span.stop,
        }),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn signature(state: &mut Parser, q: Request, kw: Token) -> Step {
    let saved = state.log.checkpoint();
    let pos = kw.span.stop;
    let start = kw.span.start;
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    function_signature::types(Key {
        q: Request { pos, ..q },
        saved,
        start,
        anchor: pos,
        is_async: false,
        generator: false,
        owner: Owner::Constructor,
    })
}

fn quoted(src: Input<'_, '_>, state: &mut Parser, q: Request, kw: Token) -> Step {
    let Some(same) = constructor_word::decoded(src.src, kw.span.start) else {
        return failed(ParseError::Miss);
    };
    let next = match scan(src, kw.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if same && next.kind == TokenKind::LeftParen {
        signature(state, q, kw)
    } else {
        failed(ParseError::Miss)
    }
}

pub(super) fn constructor(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let kw = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(kw) => kw,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if kw.kind == TokenKind::KwConstructor {
        if invalid_escape(q.context, kw.flags) {
            return failed(ParseError::SyntaxError {
                offset: kw.span.start,
            });
        }
        return signature(state, q, kw);
    }
    if kw.kind != TokenKind::StringLiteral {
        return failed(ParseError::Miss);
    }
    quoted(src, state, q, kw)
}
