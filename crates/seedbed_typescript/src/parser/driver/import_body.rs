use super::import_token::{Mode, take};
use super::{Frame, Reply, Step, TypeFrame, cursor, failed, import_tail, pending, type_close};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{NodeId, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::token::TokenKind;
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Lead {
    saved: usize,
    q: Request,
    start: usize,
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let kw = match take(
        src,
        state,
        q.pos,
        TokenKind::KwImport,
        Mode::Word(q.context),
    ) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let pos = match take(src, state, kw.stop, TokenKind::LeftParen, Mode::Required) {
        Ok(span) => span.stop,
        Err(e) => return failed(e),
    };
    let lead = Lead {
        saved,
        q: Request { pos, ..q },
        start: kw.start,
    };
    Step::Call(
        Rule::Node(NodeRule::Type),
        lead.q,
        Frame::Types(Box::new(TypeFrame::ImportOperand(lead))),
    )
}

pub(super) fn after_operand(state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(arg) => Step::Call(
                Rule::Node(NodeRule::ImportTypeAttributes),
                Request {
                    pos: arg.stop,
                    ..lead.q
                },
                Frame::Types(Box::new(TypeFrame::ImportOptions(lead, arg))),
            ),
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: lead.q.pos })
        }
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

fn close(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    (arg, attrs): (NodeId, Option<NodeId>),
    pos: usize,
) -> Step {
    let pos = match type_close::read(
        src,
        state,
        pos,
        TokenKind::RightParen,
        lead.q.context.type_probe,
    ) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    let head = import_tail::Head {
        saved: lead.saved,
        q: Request { pos, ..lead.q },
        start: lead.start,
        arg,
        attrs,
    };
    import_tail::start(src, state, head)
}

pub(super) fn after_options(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    arg: cursor::Read,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::At(attrs, stop)) => close(src, state, lead, (arg.node.id, Some(attrs.id)), stop),
        Err(StageError::Parse(ParseError::Miss)) => {
            close(src, state, lead, (arg.node.id, None), arg.stop)
        }
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}
