use super::type_declaration::{self, Lead};
use super::{Frame, Reply, Step, TypeFrame, failed, list, pending, publish, type_close};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{DelimitedRule, ItemsRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;
use alloc::boxed::Box;

pub(super) struct Header {
    saved: usize,
    start: usize,
    depth: usize,
    context: Context,
    ident: NodeId,
    params: Option<Items>,
}

pub(super) struct Tail {
    header: Header,
    clauses: Option<Items>,
    pos: usize,
}

pub(super) enum Phase {
    Parameters(Lead),
    Clause(Header, list::Head, bool),
    Members(Tail),
}

fn close(src: Input<'_, '_>, state: &mut Parser, tail: Tail, members: Items) -> Step {
    let stop = match type_close::required(src, state, members.span.stop, TokenKind::RightBrace) {
        Ok(end) => end,
        Err(e) => return failed(e),
    };
    let header = tail.header;
    publish(
        state,
        Node {
            span: Span {
                start: header.start,
                stop,
            },
            context: header.context,
            kind: Kind::InterfaceDeclaration(header.ident, header.params, tail.clauses, members),
        },
    )
}

fn after_members(src: Input<'_, '_>, state: &mut Parser, tail: Tail, reply: Reply) -> Step {
    match reply {
        Ok(Value::Items(items)) => close(src, state, tail, items),
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: tail.pos })
        }
        Err(StageError::Pending(target)) => pending(state, tail.header.saved, target),
        other => Step::Done(other),
    }
}

fn members(
    src: Input<'_, '_>,
    state: &mut Parser,
    header: Header,
    clauses: Option<Items>,
    pos: usize,
) -> Step {
    let pos = match type_close::required(src, state, pos, TokenKind::LeftBrace) {
        Ok(end) => end,
        Err(e) => return failed(e),
    };
    Step::Call(
        Rule::Items(ItemsRule::TypeMemberList),
        Request {
            pos,
            depth: header.depth,
            context: header.context,
        },
        Frame::Types(Box::new(TypeFrame::Interface(Phase::Members(Tail {
            header,
            clauses,
            pos,
        })))),
    )
}

fn request(header: Header, list: list::Head, empty: bool) -> Step {
    let pos = list.items.span.stop;
    Step::Call(
        Rule::Node(NodeRule::HeritageClause),
        Request {
            pos,
            depth: header.depth,
            context: header.context,
        },
        Frame::Types(Box::new(TypeFrame::Interface(Phase::Clause(
            header, list, empty,
        )))),
    )
}

fn after_clause(
    src: Input<'_, '_>,
    state: &mut Parser,
    header: Header,
    group: (list::Head, bool),
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(n)) => {
            let stop = n.span.stop;
            request(header, list::append(group.0, n, stop, false), false)
        }
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = group.0.items.span.stop;
            let clauses = if group.1 { None } else { Some(group.0.items) };
            members(src, state, header, clauses, pos)
        }
        Err(StageError::Pending(target)) => pending(state, header.saved, target),
        other => Step::Done(other),
    }
}

fn clauses(lead: Lead, params: Option<Items>, pos: usize) -> Step {
    let head = list::begin(
        lead.saved,
        lead.q,
        Span {
            start: pos,
            stop: pos,
        },
    );
    let header = Header {
        saved: lead.saved,
        start: lead.start,
        depth: lead.q.depth,
        context: lead.q.context,
        ident: lead.ident,
        params,
    };
    request(header, head, true)
}

fn after_parameters(state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, params)) => clauses(lead, Some(params), span.stop),
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = lead.pos;
            clauses(lead, None, pos)
        }
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Parameters(lead) => after_parameters(state, lead, reply),
        Phase::Clause(header, list, empty) => {
            after_clause(src, state, header, (list, empty), reply)
        }
        Phase::Members(tail) => after_members(src, state, tail, reply),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    match type_declaration::head(src, state, q, TokenKind::KwInterface) {
        Ok(lead) => Step::Call(
            Rule::Delimited(DelimitedRule::TypeParameters),
            Request { pos: lead.pos, ..q },
            Frame::Types(Box::new(TypeFrame::Interface(Phase::Parameters(lead)))),
        ),
        Err(e) => failed(e),
    }
}
