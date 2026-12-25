use super::module_statement::{self, Lead};
use super::{Frame, ModuleFrame, Reply, Step, cursor, failed, missing_expression, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::token::{Goal, Token, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Owner {
    Import(Option<NodeId>),
    Export(bool, Option<NodeId>),
}

#[derive(Clone, Copy)]
pub(super) struct Head {
    pub(super) lead: Lead,
    pub(super) owner: Owner,
}

#[derive(Clone, Copy)]
pub(super) struct Source {
    pub(super) head: Head,
    pub(super) node: NodeId,
    pub(super) pos: usize,
}

fn exported(owner: Owner) -> bool {
    matches!(owner, Owner::Export(_, _))
}

fn complete(
    src: Input<'_, '_>,
    state: &mut Parser,
    source: Source,
    attrs: Option<NodeId>,
    pos: usize,
) -> Step {
    let head = source.head;
    let kind = match head.owner {
        Owner::Import(clause) => Kind::ImportDeclaration(clause, source.node, attrs),
        Owner::Export(typed, clause) => {
            Kind::ExportDeclaration(typed, clause, Some(source.node), attrs)
        }
    };
    module_statement::finish(src, state, (head.lead, exported(head.owner)), kind, pos)
}

pub(super) fn after_attrs(
    src: Input<'_, '_>,
    state: &mut Parser,
    source: Source,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(n)) => complete(src, state, source, Some(n.id), n.span.stop),
        Err(StageError::Parse(ParseError::Miss)) => complete(src, state, source, None, source.pos),
        Err(StageError::Pending(target)) => pending(state, source.head.lead.saved, target),
        other => Step::Done(other),
    }
}

fn allowed(exported: bool, t: &Token) -> bool {
    !t.preceding_line_break() || (!exported && t.kind == TokenKind::KwWith)
}

fn attached(src: Input<'_, '_>, state: &mut Parser, source: Source) -> Step {
    let next = match scan(src, source.pos, Goal::Normal, state.mode) {
        Ok(next) => next,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let head = source.head;
    let export = exported(head.owner);
    if !allowed(export, &next) {
        return complete(src, state, source, None, source.pos);
    }
    let q = head.lead.q;
    let child = Request {
        pos: source.pos,
        context: module_statement::scope(q.context, export),
        ..q
    };
    Step::Call(
        Rule::Node(NodeRule::ModuleAttributes),
        child,
        Frame::Modules(ModuleFrame::Attributes(source)),
    )
}

pub(super) fn after_source(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    pos: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => {
            let Some(item) = cursor::unpack(&value) else {
                return Step::Done(Ok(value));
            };
            let source = Source {
                head,
                node: item.node.id,
                pos: item.stop,
            };
            attached(src, state, source)
        }
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, pos),
        Err(StageError::Pending(target)) => pending(state, head.lead.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn operand(head: Head, pos: usize) -> Step {
    let q = head.lead.q;
    let child = Request {
        pos,
        context: module_statement::scope(q.context, exported(head.owner)),
        ..q
    };
    Step::Call(
        Rule::Node(NodeRule::ModuleSpecifier),
        child,
        Frame::Modules(ModuleFrame::Source(head, pos)),
    )
}

fn local(src: Input<'_, '_>, state: &mut Parser, head: Head, pos: usize) -> Step {
    match head.owner {
        Owner::Import(_) => module_statement::rollback(state, head.lead.saved),
        Owner::Export(typed, clause) => {
            let kind = Kind::ExportDeclaration(typed, clause, None, None);
            module_statement::finish(src, state, (head.lead, true), kind, pos)
        }
    }
}

pub(super) fn from(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    pos: usize,
    required: bool,
) -> Step {
    let t = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind != TokenKind::KwFrom {
        if required {
            return failed(ParseError::SyntaxError {
                offset: t.span.start,
            });
        }
        return local(src, state, head, pos);
    }
    if invalid_escape(head.lead.q.context, t.flags) {
        return failed(ParseError::SyntaxError {
            offset: t.span.start,
        });
    }
    let stop = t.span.stop;
    if let Err(e) = state.log.push(t) {
        return failed(e);
    }
    operand(head, stop)
}
