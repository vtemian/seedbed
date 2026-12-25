use super::{Frame, Reply, Step, TypeFrame, failed, heritage_look, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Head(Request, usize),
    Types(Request, usize, Parsed),
}

pub(super) fn element(src: Input<'_, '_>, state: &Parser, q: Request) -> Step {
    match heritage_look::ahead(src, state.mode, q) {
        Err(e) => failed(e),
        Ok(false) => failed(ParseError::Miss),
        Ok(true) => Step::Call(
            Rule::Node(NodeRule::LeftHandSide),
            q,
            Frame::Types(Box::new(TypeFrame::Heritage(Phase::Head(
                q,
                state.log.checkpoint(),
            )))),
        ),
    }
}

fn instantiated(state: &Parser, id: NodeId) -> bool {
    let Some(node) = state.node(id) else {
        return false;
    };
    matches!(
        node.kind,
        Kind::ExpressionWithTypeArguments(..) | Kind::HeritageBase(_)
    )
}

fn wrap(
    state: &mut Parser,
    context: Context,
    left: Parsed,
    types: Option<Items>,
    stop: usize,
) -> Step {
    let kind = match types {
        Some(args) => Kind::ExpressionWithTypeArguments(left.id, args),
        None => Kind::HeritageBase(left.id),
    };
    publish(
        state,
        Node {
            span: Span {
                start: left.span.start,
                stop,
            },
            context,
            kind,
        },
    )
}

fn suffix(src: Input<'_, '_>, state: &mut Parser, q: Request, saved: usize, left: Parsed) -> Step {
    if instantiated(state, left.id) {
        return Step::Done(Ok(Value::Node(left)));
    }
    let pos = left.span.stop;
    let next = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind != TokenKind::Less {
        return wrap(state, q.context, left, None, pos);
    }
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeArguments),
        Request { pos, ..q },
        Frame::Types(Box::new(TypeFrame::Heritage(Phase::Types(q, saved, left)))),
    )
}

fn after_types(state: &mut Parser, q: Request, saved: usize, left: Parsed, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, types)) => wrap(state, q.context, left, Some(types), span.stop),
        Err(StageError::Parse(ParseError::Miss)) => {
            let stop = left.span.stop;
            wrap(state, q.context, left, None, stop)
        }
        Err(StageError::Pending(target)) => pending(state, saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Head(q, saved) => match reply {
            Ok(Value::Node(left)) => suffix(src, state, q, saved, left),
            other => Step::Done(other),
        },
        Phase::Types(q, saved, left) => after_types(state, q, saved, left, reply),
    }
}
