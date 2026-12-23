use super::chain::{self, Phase, Work};
use super::{Frame, Reply, Step, failed};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Access, Items, Parser, Request};
use crate::parser::keyword_head::property_or_eof;
use crate::parser::named::{parse_property_access, property_word};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::scanner::scan;
use crate::token::{Goal, TokenKind};

pub(super) enum Branch {
    Call,
    Element,
    Tag,
    Angle(usize),
    Probe(usize),
    Strict(usize),
    TypedTag(usize, Items, usize),
    TypedCall(usize, Items, usize),
}

pub(super) fn call(work: Work) -> Step {
    Step::Call(
        Rule::Delimited(DelimitedRule::Arguments),
        work.q,
        Frame::Optional(work, Branch::Call),
    )
}

pub(super) fn tag(work: Work) -> Step {
    Step::Call(
        Rule::Node(NodeRule::TaggedTemplate),
        work.q,
        Frame::Optional(work, Branch::Tag),
    )
}

fn element(work: Work) -> Step {
    Step::Call(
        Rule::Node(NodeRule::ElementAccess),
        work.q,
        Frame::Optional(work, Branch::Element),
    )
}

fn angle(state: &Parser, work: Work) -> Step {
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeArgumentsInExpression),
        work.q,
        Frame::Optional(work, Branch::Angle(state.log.checkpoint())),
    )
}

fn name(src: &[u8], state: &mut Parser, continuation: Work, pos: usize, first: bool) -> Step {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let allowed = if first {
        property_word(item.kind)
    } else {
        property_or_eof(item.kind)
    };
    if !allowed {
        return failed(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    let q = Request {
        pos,
        ..continuation.q
    };
    let n = match parse_property_access(src, state, q) {
        Ok(n) => n,
        Err(ParseError::Miss) => return failed(ParseError::SyntaxError { offset: pos }),
        Err(e) => return failed(e),
    };
    if item.kind == TokenKind::PrivateIdentifier {
        return failed(ParseError::SyntaxError { offset: pos });
    }
    chain::accept(continuation, Access::Property(n.id), n.span.stop)
}

fn property(src: &[u8], state: &mut Parser, work: Work) -> Step {
    let dot = match scan(src, work.q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if dot.kind != TokenKind::Dot {
        return chain::miss(src, state, work);
    }
    let pos = dot.span.stop;
    if let Err(e) = state.log.push(dot) {
        return failed(e);
    }
    name(src, state, work, pos, false)
}

fn fallback(src: &[u8], state: &mut Parser, work: Work) -> Step {
    match work.phase {
        Phase::First => {
            let pos = work.q.pos;
            name(src, state, work, pos, true)
        }
        Phase::Tagged(_) => chain::miss(src, state, work),
        Phase::Member(..) => {
            if work.q.context.decorator {
                property(src, state, work)
            } else {
                element(work)
            }
        }
    }
}

fn probe(src: &[u8], state: &mut Parser, work: Work, saved: usize) -> Step {
    if work.q.context.type_probe {
        return fallback(src, state, work);
    }
    let mut child = work.q;
    child.context.type_probe = true;
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeArgumentsInExpression),
        child,
        Frame::Optional(work, Branch::Probe(saved)),
    )
}

fn after_probe(src: &[u8], state: &mut Parser, work: Work, saved: usize, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(..)) => {
            state.log.rewind(saved);
            Step::Call(
                Rule::Delimited(DelimitedRule::TypeArguments),
                work.q,
                Frame::Optional(work, Branch::Strict(saved)),
            )
        }
        Err(StageError::Parse(
            ParseError::Miss | ParseError::SyntaxError { .. } | ParseError::Lexical(_),
        )) => {
            state.log.rewind(saved);
            fallback(src, state, work)
        }
        other => chain::reject(state, work, other),
    }
}

fn after_strict(src: &[u8], state: &mut Parser, work: Work, saved: usize, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(..)) | Err(StageError::Parse(ParseError::Miss)) => {
            state.log.rewind(saved);
            fallback(src, state, work)
        }
        other => chain::reject(state, work, other),
    }
}

fn typed_call(work: Work, saved: usize, types: Items, pos: usize) -> Step {
    Step::Call(
        Rule::Delimited(DelimitedRule::Arguments),
        Request { pos, ..work.q },
        Frame::Optional(work, Branch::TypedCall(saved, types, pos)),
    )
}

fn required(
    src: &[u8],
    state: &Parser,
    work: Work,
    saved: usize,
    types: Items,
    pos: usize,
) -> Step {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::LeftParen {
        return failed(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    typed_call(work, saved, types, pos)
}

fn after_angle(src: &[u8], state: &mut Parser, work: Work, saved: usize, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, types)) => {
            let pos = span.stop;
            if matches!(work.phase, Phase::Member(..)) {
                return typed_call(work, saved, types, pos);
            }
            Step::Call(
                Rule::Node(NodeRule::TaggedTemplate),
                Request { pos, ..work.q },
                Frame::Optional(work, Branch::TypedTag(saved, types, pos)),
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => probe(src, state, work, saved),
        other => chain::reject(state, work, other),
    }
}

fn after_typed_tag(
    src: &[u8],
    state: &mut Parser,
    work: Work,
    saved: usize,
    types: Items,
    pos: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(n)) => chain::accept(work, Access::Tagged(Some(types), n.id), n.span.stop),
        Err(StageError::Parse(ParseError::Miss)) => {
            if matches!(work.phase, Phase::First) {
                required(src, state, work, saved, types, pos)
            } else {
                state.log.rewind(saved);
                chain::miss(src, state, work)
            }
        }
        other => chain::reject(state, work, other),
    }
}

fn after_typed_call(
    src: &[u8],
    state: &mut Parser,
    work: Work,
    saved: usize,
    types: Items,
    pos: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Delimited(span, args)) => {
            chain::accept(work, Access::Call(Some(types), args), span.stop)
        }
        Err(StageError::Parse(ParseError::Miss)) => {
            if matches!(work.phase, Phase::First) {
                failed(ParseError::SyntaxError { offset: pos })
            } else {
                state.log.rewind(saved);
                fallback(src, state, work)
            }
        }
        other => chain::reject(state, work, other),
    }
}

pub(super) fn resume(
    src: &[u8],
    state: &mut Parser,
    continuation: Work,
    branch: Branch,
    reply: Reply,
) -> Step {
    match branch {
        Branch::Call => match reply {
            Ok(Value::Delimited(span, args)) => {
                chain::accept(continuation, Access::Call(None, args), span.stop)
            }
            Err(StageError::Parse(ParseError::Miss)) => {
                if matches!(continuation.phase, Phase::First) {
                    element(continuation)
                } else {
                    angle(state, continuation)
                }
            }
            other => chain::reject(state, continuation, other),
        },
        Branch::Element => match reply {
            Ok(Value::At(index, stop)) => {
                chain::accept(continuation, Access::Element(index.id), stop)
            }
            Err(StageError::Parse(ParseError::Miss)) => {
                if matches!(continuation.phase, Phase::First) {
                    tag(continuation)
                } else {
                    property(src, state, continuation)
                }
            }
            other => chain::reject(state, continuation, other),
        },
        Branch::Tag => match reply {
            Ok(Value::Node(n)) => {
                chain::accept(continuation, Access::Tagged(None, n.id), n.span.stop)
            }
            Err(StageError::Parse(ParseError::Miss)) => angle(state, continuation),
            other => chain::reject(state, continuation, other),
        },
        Branch::Angle(saved) => after_angle(src, state, continuation, saved, reply),
        Branch::Probe(saved) => after_probe(src, state, continuation, saved, reply),
        Branch::Strict(saved) => after_strict(src, state, continuation, saved, reply),
        Branch::TypedTag(saved, types, pos) => {
            after_typed_tag(src, state, continuation, saved, types, pos, reply)
        }
        Branch::TypedCall(saved, types, pos) => {
            after_typed_call(src, state, continuation, saved, types, pos, reply)
        }
    }
}

pub(super) fn start(state: &Parser, q: Request) -> Step {
    call(Work {
        q,
        saved: state.log.checkpoint(),
        phase: Phase::First,
    })
}

#[cfg(test)]
mod tests;
