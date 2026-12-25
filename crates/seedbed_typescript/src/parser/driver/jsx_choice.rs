use super::jsx_pair::strip;
use super::{Frame, JsxFrame, Reply, Step, failed};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{JsxEntry, Kind, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Next {
    Expression,
    Fragment,
    Element,
}

fn request(q: Request, rule: NodeRule, next: Next) -> Step {
    Step::Call(
        Rule::Node(rule),
        strip(q),
        Frame::Jsx(Box::new(JsxFrame::Next(q, next))),
    )
}

pub(super) fn after(q: Request, next: Next, reply: Reply) -> Step {
    if !matches!(reply, Err(StageError::Parse(ParseError::Miss))) {
        return Step::Done(reply);
    }
    match next {
        Next::Expression => request(q, NodeRule::JsxExpression, Next::Fragment),
        Next::Fragment => request(q, NodeRule::JsxFragment, Next::Element),
        Next::Element => Step::Call(Rule::Node(NodeRule::JsxElement), q, Frame::Forward),
    }
}

fn leaf(state: &mut Parser, q: Request, t: crate::token::Token, kind: Kind) -> Step {
    match record(state, strip(q).context, t, kind) {
        Ok(n) => Step::Done(Ok(Value::Node(n))),
        Err(e) => failed(e),
    }
}

pub(super) fn value(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    match scan(src, q.pos, Goal::JsxAttribute, state.mode) {
        Err(e) => failed(ParseError::Lexical(e)),
        Ok(t) if t.kind == TokenKind::StringLiteral => {
            let extended_unicode_escape = t.flags.braced;
            leaf(
                state,
                q,
                t,
                Kind::StringLiteral {
                    extended_unicode_escape,
                },
            )
        }
        Ok(_) => request(q, NodeRule::JsxExpression, Next::Fragment),
    }
}

pub(super) fn child(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    if matches!(q.context.jsx_entry, JsxEntry::Child | JsxEntry::Parent(_)) {
        let t = match scan(src, q.pos, Goal::JsxChild, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if t.kind == TokenKind::JsxText {
            return leaf(state, q, t, Kind::JsxText(false));
        }
        if t.kind == TokenKind::JsxTextAllWhiteSpaces {
            return leaf(state, q, t, Kind::JsxText(true));
        }
    }
    request(q, NodeRule::JsxSpreadChild, Next::Expression)
}

pub(super) fn root(q: Request, update: bool) -> Step {
    Step::Call(
        Rule::Node(NodeRule::JsxFragment),
        q,
        Frame::Jsx(Box::new(JsxFrame::Root(q, update))),
    )
}

fn finish(src: Input<'_, '_>, state: &Parser, q: Request, update: bool, reply: Reply) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: q.pos })
        }
        Ok(Value::Node(n)) if update => match scan(src, n.span.stop, Goal::Normal, state.mode) {
            Err(e) => failed(ParseError::Lexical(e)),
            Ok(t) if t.kind == TokenKind::Less => failed(ParseError::SyntaxError {
                offset: n.span.start,
            }),
            Ok(_) => Step::Done(Ok(Value::Node(n))),
        },
        other => Step::Done(other),
    }
}

pub(super) fn root_result(
    src: Input<'_, '_>,
    state: &Parser,
    q: Request,
    phase: (bool, bool),
    reply: Reply,
) -> Step {
    if phase.0 && matches!(reply, Err(StageError::Parse(ParseError::Miss))) {
        return Step::Call(
            Rule::Node(NodeRule::JsxElement),
            q,
            Frame::Jsx(Box::new(JsxFrame::Tag(q, phase.1))),
        );
    }
    finish(src, state, q, phase.1, reply)
}
