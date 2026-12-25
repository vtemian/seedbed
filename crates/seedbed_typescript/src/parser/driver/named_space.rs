use super::type_declaration::{self, Lead};
use super::{Frame, ModuleFrame, Reply, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::vec::Vec;

pub(super) struct Head {
    lead: Lead,
    ns: bool,
    names: Vec<Parsed>,
    pos: usize,
}

fn next(head: Head) -> Step {
    let child = Request {
        pos: head.pos,
        ..head.lead.q
    };
    Step::Call(
        Rule::Node(NodeRule::NamespaceSegment),
        child,
        Frame::Modules(ModuleFrame::Segment(head)),
    )
}

fn begin(lead: Lead, ns: bool) -> Step {
    next(Head {
        lead,
        ns,
        names: Vec::new(),
        pos: lead.pos,
    })
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    match type_declaration::head(src, state, q, TokenKind::KwModule) {
        Ok(lead) => begin(lead, false),
        Err(ParseError::Miss) => {
            match type_declaration::head(src, state, q, TokenKind::KwNamespace) {
                Ok(lead) => begin(lead, true),
                Err(e) => failed(e),
            }
        }
        Err(e) => failed(e),
    }
}

fn block(src: Input<'_, '_>, state: &Parser, head: Head) -> Step {
    let item = match scan(src, head.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::LeftBrace {
        return failed(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    let child = Request {
        pos: head.pos,
        ..head.lead.q
    };
    Step::Call(
        Rule::Node(NodeRule::ModuleBlock),
        child,
        Frame::Modules(ModuleFrame::Named(head)),
    )
}

pub(super) fn segment(
    src: Input<'_, '_>,
    state: &mut Parser,
    mut head: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(id)) => {
            head.names.push(id);
            head.pos = id.span.stop;
            next(head)
        }
        Err(StageError::Parse(ParseError::Miss)) => block(src, state, head),
        Err(StageError::Pending(target)) => pending(state, head.lead.saved, target),
        other => Step::Done(other),
    }
}

fn node(
    (context, ns): (Context, bool),
    start: usize,
    ident: NodeId,
    body: Parsed,
    nested: bool,
) -> Node {
    Node {
        span: Span {
            start,
            stop: body.span.stop,
        },
        context,
        kind: Kind::ModuleDeclaration {
            name: ident,
            body: Some(body.id),
            namespace_keyword: ns,
            nested_namespace: nested,
            global_augmentation: false,
        },
    }
}

fn finish(state: &mut Parser, head: &Head, mut child: Parsed) -> Step {
    let mut i = head.names.len();
    loop {
        if i == 0 {
            let outer = node(
                (head.lead.q.context, head.ns),
                head.lead.start,
                head.lead.ident,
                child,
                false,
            );
            return publish(state, outer);
        }
        i -= 1;
        let p = head.names[i];
        let inner = node(
            (head.lead.q.context, head.ns),
            p.span.start,
            p.id,
            child,
            true,
        );
        child = match state.push(inner) {
            Ok(id) => id,
            Err(e) => return failed(e),
        };
    }
}

pub(super) fn after_block(state: &mut Parser, head: &Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(child)) => finish(state, head, child),
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: head.pos })
        }
        Err(StageError::Pending(target)) => pending(state, head.lead.saved, target),
        other => Step::Done(other),
    }
}
