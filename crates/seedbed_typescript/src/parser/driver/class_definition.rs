use super::groups::{self, Target};
use super::groups_static::{self, Query};
use super::import_token::{self, Mode};
use super::{ClassFrame, Frame, Reply, Step, failed, list, parameter, pending, publish};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

pub(super) struct Lead {
    saved: usize,
    q: Request,
    expression: bool,
    mods: Option<Items>,
    start: usize,
}

pub(super) struct Header {
    lead: Lead,
    name: Option<NodeId>,
    params: Option<Items>,
}

pub(super) enum Phase {
    Name(Lead),
    Parameters(Lead, Option<NodeId>, usize),
    Clause(Header, list::Head, bool),
    Body(Header, Option<Items>),
}

fn body_context(mut ctx: Context) -> Context {
    ctx.await_context = ctx.declaration_export.is_some() || ctx.await_context;
    ctx.class_member = None;
    ctx
}

fn finish(state: &mut Parser, header: Header, clauses: Option<Items>, reply: Reply) -> Step {
    let lead = header.lead;
    let (end, members) = match reply {
        Ok(Value::Delimited(span, members)) => (span.stop, members),
        Err(StageError::Pending(target)) => return pending(state, lead.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => {
            return failed(ParseError::SyntaxError { offset: lead.q.pos });
        }
        other => return Step::Done(other),
    };
    let kind = if lead.expression {
        Kind::ClassExpression(lead.mods, header.name, header.params, clauses, members)
    } else {
        Kind::ClassDeclaration(header.name, header.params, clauses, members)
    };
    publish(
        state,
        Node {
            span: Span {
                start: lead.start,
                stop: end,
            },
            context: lead.q.context,
            kind,
        },
    )
}

fn members(
    src: Input<'_, '_>,
    state: &Parser,
    header: Header,
    clauses: Option<Items>,
    pos: usize,
) -> Step {
    let left = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftBrace {
        return failed(ParseError::SyntaxError {
            offset: left.span.start,
        });
    }
    let q = header.lead.q;
    let child = Request {
        pos,
        context: body_context(q.context),
        ..q
    };
    Step::Call(
        Rule::Delimited(DelimitedRule::ClassBody),
        child,
        Frame::Classes(Box::new(ClassFrame::Definition(Phase::Body(
            header, clauses,
        )))),
    )
}

fn request(header: Header, head: list::Head, empty: bool) -> Step {
    let child = Request {
        pos: head.items.span.stop,
        depth: header.lead.q.depth,
        context: body_context(header.lead.q.context),
    };
    Step::Call(
        Rule::Node(NodeRule::HeritageClause),
        child,
        Frame::Classes(Box::new(ClassFrame::Definition(Phase::Clause(
            header, head, empty,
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
        Ok(Value::Node(n)) => request(header, list::append(group.0, n, n.span.stop, false), false),
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = group.0.items.span.stop;
            let clauses = if group.1 { None } else { Some(group.0.items) };
            members(src, state, header, clauses, pos)
        }
        Err(StageError::Pending(target)) => pending(state, header.lead.saved, target),
        other => Step::Done(other),
    }
}

fn clauses(lead: Lead, name: Option<NodeId>, params: Option<Items>, pos: usize) -> Step {
    let head = list::begin(
        lead.saved,
        lead.q,
        Span {
            start: pos,
            stop: pos,
        },
    );
    request(Header { lead, name, params }, head, true)
}

fn after_parameters(
    state: &mut Parser,
    lead: Lead,
    name: Option<NodeId>,
    pos: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Delimited(span, params)) => clauses(lead, name, Some(params), span.stop),
        Err(StageError::Parse(ParseError::Miss)) => clauses(lead, name, None, pos),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

fn parameters(lead: Lead, name: Option<NodeId>, pos: usize) -> Step {
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeParameters),
        Request { pos, ..lead.q },
        Frame::Classes(Box::new(ClassFrame::Definition(Phase::Parameters(
            lead, name, pos,
        )))),
    )
}

fn after_name(state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(n)) => parameters(lead, Some(n.id), n.span.stop),
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = lead.q.pos;
            parameters(lead, None, pos)
        }
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Name(lead) => after_name(state, lead, reply),
        Phase::Parameters(lead, name, pos) => after_parameters(state, lead, name, pos, reply),
        Phase::Clause(header, head, empty) => {
            after_clause(src, state, header, (head, empty), reply)
        }
        Phase::Body(header, clauses) => finish(state, header, clauses, reply),
    }
}

fn implements(src: Input<'_, '_>, state: &Parser, pos: usize) -> bool {
    let Ok(word) = scan(src, pos, Goal::Normal, state.mode) else {
        return false;
    };
    if word.kind != TokenKind::KwImplements {
        return false;
    }
    match scan(src, word.span.stop, Goal::Normal, state.mode) {
        Ok(next) => NameRole::Property.accepts(next.kind),
        Err(_) => false,
    }
}

fn name(src: Input<'_, '_>, state: &Parser, lead: Lead) -> Step {
    if implements(src, state, lead.q.pos) {
        let pos = lead.q.pos;
        return parameters(lead, None, pos);
    }
    Step::Call(
        Rule::Node(NodeRule::BindingIdentifier),
        lead.q,
        Frame::Classes(Box::new(ClassFrame::Definition(Phase::Name(lead)))),
    )
}

fn keyword(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    saved: usize,
    prefix: (bool, Option<Items>),
) -> Step {
    let kw = match import_token::take(src, state, q.pos, TokenKind::KwClass, Mode::Word(q.context))
    {
        Ok(kw) => kw,
        Err(ParseError::Miss) => {
            state.log.rewind(saved);
            return failed(ParseError::Miss);
        }
        Err(e) => return failed(e),
    };
    let start = match &prefix.1 {
        Some(ms) => parameter::start_byte(state, ms),
        None => kw.start,
    };
    let lead = Lead {
        saved,
        q: Request { pos: kw.stop, ..q },
        expression: prefix.0,
        mods: prefix.1,
        start,
    };
    name(src, state, lead)
}

pub(super) fn exported(state: &Parser, items: &Items) -> Option<bool> {
    if groups_static::any(state, items, Query::Export) {
        Some(groups_static::any(state, items, Query::Default))
    } else {
        None
    }
}

pub(super) fn after_groups(
    src: Input<'_, '_>,
    state: &mut Parser,
    mut q: Request,
    saved: usize,
    mods: Option<Items>,
) -> Step {
    q.context.async_modifier = false;
    q.context.declaration_export = match &mods {
        Some(ms) => {
            q.pos = ms.span.stop;
            exported(state, ms)
        }
        None => None,
    };
    keyword(src, state, q, saved, (true, mods))
}

pub(super) fn expression(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let t = match scan(src, q.pos, Goal::Normal, state.mode) {
        Err(e) => return failed(ParseError::Lexical(e)),
        Ok(t) => t,
    };
    if t.kind == TokenKind::At {
        groups::begin(groups::Head {
            saved,
            inner: q,
            target: Target::ClassExpression,
        })
    } else {
        after_groups(src, state, q, saved, None)
    }
}

pub(super) fn declaration(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    keyword(src, state, q, saved, (false, None))
}
