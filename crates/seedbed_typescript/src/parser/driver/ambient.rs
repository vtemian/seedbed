use super::import_token::{self, Mode};
use super::{Frame, ModuleFrame, Reply, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, NodeId, Parser, Request};
use crate::parser::jump::read_checked_stop;
use crate::parser::named::read_export_string;
use crate::parser::primary::read_identifier_reference;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Lead {
    q: Request,
    saved: usize,
    start: usize,
    ident: NodeId,
    global: bool,
}

fn body(lead: Lead) -> Step {
    Step::Call(
        Rule::Node(NodeRule::ModuleBlock),
        lead.q,
        Frame::Modules(ModuleFrame::Ambient(lead)),
    )
}

pub(super) fn quoted(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let mode = Mode::Word(q.context);
    let kw = match import_token::take(src, state, q.pos, TokenKind::KwModule, mode) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let child = Request { pos: kw.stop, ..q };
    match read_export_string(src, state, child) {
        Ok(id) => body(Lead {
            q: Request {
                pos: id.span.stop,
                ..q
            },
            saved,
            start: kw.start,
            ident: id.id,
            global: false,
        }),
        Err(ParseError::Miss) => {
            state.log.rewind(saved);
            failed(ParseError::Miss)
        }
        Err(e) => failed(e),
    }
}

pub(super) fn global(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let word = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if word.kind != TokenKind::KwGlobal {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    match read_identifier_reference(src, state, q) {
        Ok(id) => body(Lead {
            q: Request {
                pos: id.span.stop,
                ..q
            },
            saved,
            start: id.span.start,
            ident: id.id,
            global: true,
        }),
        Err(e) => failed(e),
    }
}

fn finish(state: &mut Parser, lead: Lead, block: Option<NodeId>, stop: usize) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: lead.start,
                stop,
            },
            context: lead.q.context,
            kind: Kind::ModuleDeclaration {
                name: lead.ident,
                body: block,
                namespace_keyword: false,
                nested_namespace: false,
                global_augmentation: lead.global,
            },
        },
    )
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(n)) => finish(state, lead, Some(n.id), n.span.stop),
        Err(StageError::Parse(ParseError::Miss)) => match read_checked_stop(src, state, lead.q) {
            Ok(stop) => finish(state, lead, None, stop),
            Err(e) => failed(e),
        },
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}
