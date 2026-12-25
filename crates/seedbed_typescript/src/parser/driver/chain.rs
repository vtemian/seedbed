use super::{Frame, Reply, Step, failed, optional, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{
    Access, Chain, Context, Kind, Node, NodeId, Parsed, Parser, Request, Suffix,
};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{AccessRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;
use alloc::vec::Vec;

pub(super) enum Phase {
    First,
    Tagged(Chain),
    Member(Chain, usize, Vec<usize>),
}

pub(super) struct Work {
    pub(super) q: Request,
    pub(super) saved: usize,
    pub(super) phase: Phase,
}

fn next(q: Request, saved: usize, chain: Chain) -> Step {
    optional::tag(Work {
        q: Request {
            pos: chain.stop,
            ..q
        },
        saved,
        phase: Phase::Tagged(chain),
    })
}

pub(super) fn reject(state: &mut Parser, work: &Work, reply: Reply) -> Step {
    match reply {
        Err(StageError::Pending(target)) => pending(state, work.saved, target),
        other => Step::Done(other),
    }
}

fn member(
    src: Input<'_, '_>,
    state: &mut Parser,
    mut q: Request,
    saved: usize,
    chain: Chain,
) -> Step {
    let before = state.log.checkpoint();
    let mut bangs = Vec::new();
    loop {
        let t = match scan(src, q.pos, Goal::Normal, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if t.kind != TokenKind::Bang || t.preceding_line_break() {
            return optional::call(Work {
                q,
                saved,
                phase: Phase::Member(chain, before, bangs),
            });
        }
        q.pos = t.span.stop;
        if let Err(e) = state.log.push(t) {
            return failed(e);
        }
        bangs.push(q.pos);
    }
}

pub(super) fn miss(src: Input<'_, '_>, state: &mut Parser, work: Work) -> Step {
    match work.phase {
        Phase::First => failed(ParseError::Miss),
        Phase::Tagged(chain) => member(src, state, work.q, work.saved, chain),
        Phase::Member(chain, before, _) => {
            state.log.rewind(before);
            Step::Done(Ok(Value::Chain(chain)))
        }
    }
}

fn extend(mut parts: Vec<Suffix>, bangs: &[usize]) -> Vec<Suffix> {
    let mut i = 0;
    while i < bangs.len() {
        parts.push(Suffix {
            action: Access::NonNull,
            stop: bangs[i],
        });
        i += 1;
    }
    parts
}

fn append(q: Request, saved: usize, mut chain: Chain, item: Suffix) -> Step {
    chain.stop = item.stop;
    chain.rest.push(item);
    next(q, saved, chain)
}

pub(super) fn accept(work: Work, action: Access, stop: usize) -> Step {
    let item = Suffix { action, stop };
    match work.phase {
        Phase::First => Step::Done(Ok(Value::Access(Box::new(item)))),
        Phase::Tagged(chain) => append(work.q, work.saved, chain, item),
        Phase::Member(mut chain, _, bangs) => {
            chain.rest = extend(chain.rest, &bangs);
            append(work.q, work.saved, chain, item)
        }
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let t = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind != TokenKind::QuestionDot {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let question = match record(state, q.context, t, Kind::QuestionDotToken) {
        Ok(n) => n,
        Err(e) => return failed(e),
    };
    let child = Request {
        pos: question.span.stop,
        ..q
    };
    Step::Call(
        Rule::Access(AccessRule::OptionalSuffix),
        child,
        Frame::ChainStart(child, saved, question.id),
    )
}

pub(super) fn after_first(
    state: &mut Parser,
    child: Request,
    saved: usize,
    question: NodeId,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Access(first)) => {
            let chain = Chain {
                question,
                stop: first.stop,
                first,
                rest: Vec::new(),
            };
            next(child, saved, chain)
        }
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: child.pos })
        }
        Err(StageError::Pending(target)) => pending(state, saved, target),
        other => Step::Done(other),
    }
}

fn build(
    state: &mut Parser,
    context: Context,
    left: Parsed,
    question: Option<NodeId>,
    item: Suffix,
) -> Result<Parsed, ParseError> {
    state.push(Node {
        span: Span {
            start: left.span.start,
            stop: item.stop,
        },
        context,
        kind: Kind::Optional(left.id, question, item.action),
    })
}

fn fold(
    state: &mut Parser,
    context: Context,
    mut left: Parsed,
    mut rest: Vec<Suffix>,
) -> Result<Parsed, ParseError> {
    let mut i = 0;
    while i < rest.len() {
        let item = core::mem::replace(
            &mut rest[i],
            Suffix {
                action: Access::NonNull,
                stop: 0,
            },
        );
        left = build(state, context, left, None, item)?;
        i += 1;
    }
    Ok(left)
}

pub(super) fn apply(
    state: &mut Parser,
    context: Context,
    base: Parsed,
    chain: Chain,
) -> Result<Parsed, ParseError> {
    let left = build(state, context, base, Some(chain.question), *chain.first)?;
    fold(state, context, left, chain.rest)
}
