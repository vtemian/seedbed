use super::function_signature::{self, Key, Owner};
use super::import_token::{Mode as Read, take};
use super::{Frame, Reply, SignatureFrame, Step, failed, pending};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use alloc::boxed::Box;

pub(super) struct Lead {
    q: Request,
    saved: usize,
    start: usize,
    expression: bool,
    modifier: Option<Span>,
}

pub(super) struct Name {
    lead: Lead,
    star: Option<Span>,
    anchor: usize,
}

fn is_async(lead: &Lead) -> bool {
    if lead.expression {
        lead.modifier.is_some()
    } else {
        lead.q.context.async_modifier
    }
}

fn signature(name: Name, id: Option<NodeId>, pos: usize) -> Step {
    let lead = name.lead;
    let owner = if lead.expression {
        Owner::Expression(lead.q.pos, lead.modifier, name.star, id)
    } else {
        Owner::Declaration(name.star, id)
    };
    function_signature::types(Key {
        q: Request { pos, ..lead.q },
        saved: lead.saved,
        start: lead.start,
        anchor: name.anchor,
        is_async: is_async(&lead),
        generator: name.star.is_some(),
        owner,
    })
}

pub(super) fn resume(state: &mut Parser, name: Name, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(n)) => signature(name, Some(n.id), n.span.stop),
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = name.anchor;
            signature(name, None, pos)
        }
        Err(StageError::Pending(target)) => pending(state, name.lead.saved, target),
        other => Step::Done(other),
    }
}

fn name_context(name: &Name) -> Context {
    let outer = name.lead.q.context;
    if name.lead.expression {
        Context {
            yield_context: outer.yield_context || name.star.is_some(),
            await_context: outer.await_context || is_async(&name.lead),
            ..function_signature::inner(outer, true)
        }
    } else {
        outer
    }
}

fn request(name: Name) -> Step {
    let context = name_context(&name);
    let q = Request {
        pos: name.anchor,
        context,
        ..name.lead.q
    };
    Step::Call(
        Rule::Node(NodeRule::BindingIdentifier),
        q,
        Frame::Signatures(Box::new(SignatureFrame::FunctionName(name))),
    )
}

fn permits(outer: Context, kind: TokenKind) -> bool {
    matches!(outer.declaration_export, Some(true)) || NameRole::Ordinary.accepts(kind)
}

fn name(src: Input<'_, '_>, mode: Mode, head: Name) -> Step {
    if !head.lead.expression {
        let t = match scan(src, head.anchor, Goal::Normal, mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if !permits(head.lead.q.context, t.kind) {
            return failed(ParseError::SyntaxError {
                offset: t.span.start,
            });
        }
    }
    request(head)
}

fn star(src: Input<'_, '_>, state: &mut Parser, lead: Lead, pos: usize) -> Step {
    if let Ok(t) = scan(src, pos, Goal::Normal, state.mode)
        && t.kind == TokenKind::Star
    {
        let span = t.span;
        if let Err(e) = state.log.push(t) {
            return failed(e);
        }
        return name(
            src,
            state.mode,
            Name {
                lead,
                star: Some(span),
                anchor: span.stop,
            },
        );
    }
    name(
        src,
        state.mode,
        Name {
            lead,
            star: None,
            anchor: pos,
        },
    )
}

fn async_ahead(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    let Ok(kw) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if kw.kind != TokenKind::KwAsync {
        return false;
    }
    let Ok(t) = scan(src, kw.span.stop, Goal::Normal, mode) else {
        return false;
    };
    t.kind == TokenKind::KwFunction && !t.preceding_line_break()
}

fn asynchronous(src: Input<'_, '_>, state: &mut Parser, q: Request, saved: usize) -> Step {
    if !async_ahead(src, state.mode, q.pos) {
        return failed(ParseError::Miss);
    }
    let mode = Read::Word(q.context);
    let kw = match take(src, state, q.pos, TokenKind::KwAsync, mode) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let function = match take(src, state, kw.stop, TokenKind::KwFunction, mode) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let lead = Lead {
        q,
        saved,
        start: kw.start,
        expression: true,
        modifier: Some(kw),
    };
    star(src, state, lead, function.stop)
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request, expression: bool) -> Step {
    let saved = state.log.checkpoint();
    let keyword = match take(
        src,
        state,
        q.pos,
        TokenKind::KwFunction,
        Read::Word(q.context),
    ) {
        Ok(function_keyword) => function_keyword,
        Err(ParseError::Miss) => {
            if expression {
                return asynchronous(src, state, q, saved);
            }
            return failed(ParseError::Miss);
        }
        Err(e) => return failed(e),
    };
    let lead = Lead {
        q,
        saved,
        start: keyword.start,
        expression,
        modifier: None,
    };
    star(src, state, lead, keyword.stop)
}
