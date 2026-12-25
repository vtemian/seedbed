use super::import_token::{self, Mode};
use super::{
    Frame, Reply, StatementFrame, Step, cursor, failed, missing_expression, pending, publish,
};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::jump;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Lead {
    q: Request,
    start: usize,
    saved: usize,
    throwing: bool,
}

pub(super) fn finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    start: usize,
    kind: Kind,
) -> Step {
    let stop = match jump::read_checked_stop(src, state, q) {
        Ok(pos) => pos,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span { start, stop },
            context: q.context,
            kind,
        },
    )
}

fn implicit(src: Input<'_, '_>, state: &mut Parser, lead: Lead) -> Step {
    let pos = lead.q.pos;
    let missing = Node {
        span: Span {
            start: pos,
            stop: pos,
        },
        context: lead.q.context,
        kind: Kind::Identifier,
    };
    match state.push(missing) {
        Ok(item) => finish(
            src,
            state,
            lead.q,
            lead.start,
            Kind::ThrowStatement(item.id),
        ),
        Err(e) => failed(e),
    }
}

fn operand(lead: Lead) -> Step {
    let child = Request {
        context: Context {
            allow_in: true,
            ..lead.q.context
        },
        ..lead.q
    };
    Step::Call(
        Rule::Node(NodeRule::Expression),
        child,
        Frame::Statements(StatementFrame::Jump(lead)),
    )
}

fn route(src: Input<'_, '_>, state: &mut Parser, lead: Lead, next: &Token) -> Step {
    if lead.throwing {
        if next.preceding_line_break() {
            return implicit(src, state, lead);
        }
    } else if jump::ends_statement(next) {
        return finish(src, state, lead.q, lead.start, Kind::ReturnStatement(None));
    }
    operand(lead)
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request, throwing: bool) -> Step {
    let saved = state.log.checkpoint();
    let kind = if throwing {
        TokenKind::KwThrow
    } else {
        TokenKind::KwReturn
    };
    let kw = match import_token::take(src, state, q.pos, kind, Mode::Word(q.context)) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let next = match scan(src, kw.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let lead = Lead {
        q: Request { pos: kw.stop, ..q },
        start: kw.start,
        saved,
        throwing,
    };
    route(src, state, lead, &next)
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => {
                let kind = if lead.throwing {
                    Kind::ThrowStatement(item.node.id)
                } else {
                    Kind::ReturnStatement(Some(item.node.id))
                };
                let q = Request {
                    pos: item.stop,
                    ..lead.q
                };
                finish(src, state, q, lead.start, kind)
            }
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, lead.q.pos),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}
