use super::{Frame, Reply, Step, failed, missing_expression, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{
    Context, Items, Kind, Node, NodeId, Parser, Request, parse_async_arrow_head,
};
use crate::parser::primary::record;
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Lead {
    q: Request,
    saved: usize,
    is_async: bool,
    definite: bool,
}

#[derive(Clone, Copy)]
pub(super) struct Head {
    lead: Lead,
    start: usize,
    modifier: Option<NodeId>,
}

pub(super) struct Body {
    head: Head,
    parameters: Items,
    result: Option<NodeId>,
    marker: NodeId,
    stop: usize,
}

pub(super) enum Phase {
    Parameters(Head),
    Annotation(Head, Items, usize),
    Body(Body),
}

fn rollback(state: &mut Parser, saved: usize) -> Step {
    state.log.rewind(saved);
    failed(ParseError::Miss)
}

fn reject(state: &mut Parser, lead: Lead, error: StageError) -> Step {
    match error {
        StageError::Pending(target) => pending(state, lead.saved, target),
        StageError::Parse(ParseError::Miss) => {
            if lead.definite {
                failed(ParseError::SyntaxError { offset: lead.q.pos })
            } else {
                rollback(state, lead.saved)
            }
        }
        StageError::Parse(e) => {
            if lead.definite || matches!(e, ParseError::Exhausted | ParseError::TooLarge) {
                failed(e)
            } else {
                rollback(state, lead.saved)
            }
        }
    }
}

fn parameters(head: Head, pos: usize) -> Step {
    let q = head.lead.q;
    let context = Context {
        yield_context: false,
        await_context: head.lead.is_async,
        parameter_outer_await: q.context.await_context,
        allow_arrow_return: true,
        ..q.context
    };
    Step::Call(
        Rule::Delimited(DelimitedRule::ParenthesizedHead),
        Request { pos, context, ..q },
        Frame::ParenArrow(Phase::Parameters(head)),
    )
}

pub(super) fn start(
    src: &[u8],
    state: &mut Parser,
    q: Request,
    is_async: bool,
    definite: bool,
) -> Step {
    let lead = Lead {
        q,
        saved: state.log.checkpoint(),
        is_async,
        definite,
    };
    if is_async {
        match parse_async_arrow_head(src, state, q) {
            Ok(kw) => parameters(
                Head {
                    lead,
                    start: kw.span.start,
                    modifier: Some(kw.id),
                },
                kw.span.stop,
            ),
            Err(e) => reject(state, lead, StageError::Parse(e)),
        }
    } else {
        match scan(src, q.pos, Goal::Normal, state.mode) {
            Ok(t) => parameters(
                Head {
                    lead,
                    start: t.span.start,
                    modifier: None,
                },
                q.pos,
            ),
            Err(e) => reject(state, lead, StageError::Parse(ParseError::Lexical(e))),
        }
    }
}

fn annotation(head: Head, parameters: Items, pos: usize) -> Step {
    Step::Call(
        Rule::Node(NodeRule::ReturnAnnotation),
        Request { pos, ..head.lead.q },
        Frame::ParenArrow(Phase::Annotation(head, parameters, pos)),
    )
}

fn body(input: Body) -> Step {
    let lead = input.head.lead;
    let context = Context {
        yield_context: false,
        await_context: lead.is_async,
        allow_arrow_return: lead.definite || lead.q.context.allow_arrow_return,
        ..lead.q.context
    };
    Step::Call(
        Rule::Node(NodeRule::ConciseBody),
        Request {
            pos: input.stop,
            context,
            ..lead.q
        },
        Frame::ParenArrow(Phase::Body(input)),
    )
}

fn marker(
    src: &[u8],
    state: &mut Parser,
    head: Head,
    parameters: Items,
    result: Option<NodeId>,
    pos: usize,
) -> Step {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return reject(state, head.lead, StageError::Parse(ParseError::Lexical(e))),
    };
    if item.kind != TokenKind::Arrow {
        return reject(
            state,
            head.lead,
            StageError::Parse(ParseError::SyntaxError {
                offset: item.span.start,
            }),
        );
    }
    let arrow = match record(
        state,
        head.lead.q.context,
        item,
        Kind::EqualsGreaterThanToken,
    ) {
        Ok(x) => x,
        Err(e) => return failed(e),
    };
    body(Body {
        head,
        parameters,
        result,
        marker: arrow.id,
        stop: arrow.span.stop,
    })
}

fn colon(src: &[u8], mode: Mode, pos: usize) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t.kind == TokenKind::Colon,
        Err(_) => false,
    }
}

fn needs_colon(input: &Body) -> bool {
    let lead = input.head.lead;
    !lead.definite && (!lead.q.context.allow_arrow_return && input.result.is_some())
}

fn finish(src: &[u8], state: &mut Parser, input: Body, reply: Reply) -> Step {
    let lead = input.head.lead;
    match reply {
        Ok(Value::Node(value)) => {
            if needs_colon(&input) && !colon(src, state.mode, value.span.stop) {
                return rollback(state, lead.saved);
            }
            publish(
                state,
                Node {
                    span: Span {
                        start: input.head.start,
                        stop: value.span.stop,
                    },
                    context: lead.q.context,
                    kind: Kind::ParenArrow {
                        pos: lead.q.pos,
                        modifier: input.head.modifier,
                        parameters: input.parameters,
                        result: input.result,
                        marker: input.marker,
                        body: value.id,
                    },
                },
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, input.stop),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(src: &[u8], state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Parameters(head) => match reply {
            Ok(Value::Delimited(span, params)) => annotation(head, params, span.stop),
            Err(e) => reject(state, head.lead, e),
            other => Step::Done(other),
        },
        Phase::Annotation(head, params, pos) => match reply {
            Ok(Value::Node(ty)) => marker(src, state, head, params, Some(ty.id), ty.span.stop),
            Err(StageError::Parse(ParseError::Miss)) => marker(src, state, head, params, None, pos),
            Err(e) => reject(state, head.lead, e),
            other => Step::Done(other),
        },
        Phase::Body(input) => finish(src, state, input, reply),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, Mode, ParseError, Rule};

    const HEAD: Rule = Rule::Delimited(DelimitedRule::ParenthesizedHead);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                yield_context: true,
                allow_in: false,
                allow_arrow_return: false,
                ..Context::root()
            },
        }
    }

    #[test]
    fn head_spends_one_level_and_keeps_both_ranges() {
        let src = b"  ( x, y, ) => x";
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"x", &mut s, request(1), HEAD),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"x", &mut s, request(2), HEAD),
            Err(StageError::Parse(ParseError::Miss))
        ));
        let Ok(Value::Delimited(span, list)) = probe_incremental(src, &mut s, request(9), HEAD)
        else {
            panic!("expected parameters")
        };
        assert_eq!((span.start, span.stop), (2, 11));
        assert_eq!((list.span.start, list.span.stop), (3, 9));
        assert!(list.trailing_comma);
        assert_eq!(list.values.len(), 2);
        assert_eq!(s.log.checkpoint(), 6);
    }
}
