use super::arrow_probe::{Decision, decide};
use super::arrow_read::{Lead, read};
use super::{Frame, Reply, Step, cursor, failed, missing_expression, paren_arrow, pending};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, NodeId, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Mode, Token};

pub(super) struct Head {
    saved: usize,
    context: Context,
    start: usize,
    pos: usize,
    modifier: Option<NodeId>,
    parameter_start: usize,
    parameter: NodeId,
    marker: NodeId,
    body_start: usize,
}

fn commit_modifier(
    state: &mut Parser,
    q: Request,
    modifier: Option<Token>,
    first: usize,
) -> Result<(usize, Option<NodeId>, usize), ParseError> {
    if let Some(item) = modifier {
        let kw = record(state, q.context, item, Kind::AsyncKeyword)?;
        Ok((kw.span.start, Some(kw.id), kw.span.stop))
    } else {
        Ok((first, None, q.pos))
    }
}

fn commit(state: &mut Parser, q: Request, lead: Lead) -> Result<Head, ParseError> {
    let saved = state.log.checkpoint();
    let context = q.context;
    let (start, modifier, parameter_start) =
        commit_modifier(state, q, lead.modifier, lead.parameter.span.start)?;
    let identifier = record(state, context, lead.parameter, Kind::Identifier)?;
    let parameter = state.push(Node {
        span: identifier.span,
        context,
        kind: Kind::SingleParameter(identifier.id),
    })?;
    let marker = record(state, context, lead.marker, Kind::EqualsGreaterThanToken)?;
    Ok(Head {
        saved,
        context,
        start,
        pos: q.pos,
        modifier,
        parameter_start,
        parameter: parameter.id,
        marker: marker.id,
        body_start: marker.span.stop,
    })
}

fn body(state: &mut Parser, q: Request, lead: Lead, is_async: bool) -> Step {
    let head = match commit(state, q, lead) {
        Ok(h) => h,
        Err(e) => return failed(e),
    };
    let child = Request {
        pos: head.body_start,
        depth: q.depth,
        context: Context {
            yield_context: false,
            await_context: is_async,
            ..q.context
        },
    };
    Step::Call(
        Rule::Node(NodeRule::ConciseBody),
        child,
        Frame::ArrowBody(head),
    )
}

struct Candidate {
    generic: bool,
    definite: bool,
}

fn pick(
    src: Input<'_, '_>,
    mode: Mode,
    q: Request,
    is_async: bool,
    generic: bool,
) -> Result<Candidate, ParseError> {
    let definite = match decide(src, mode, q, is_async, generic) {
        Ok(Decision::Possible) => false,
        Ok(Decision::Definite) => true,
        Ok(Decision::Declined) => return Err(ParseError::Miss),
        Err(e) => return Err(e),
    };
    Ok(Candidate { generic, definite })
}

fn candidate(
    src: Input<'_, '_>,
    mode: Mode,
    q: Request,
    is_async: bool,
) -> Result<Candidate, ParseError> {
    match pick(src, mode, q, is_async, false) {
        Err(ParseError::Miss) => {
            if src.javascript.is_some() {
                Err(ParseError::Miss)
            } else {
                pick(src, mode, q, is_async, true)
            }
        }
        other => other,
    }
}

fn delimited(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    match candidate(src, state.mode, q, false) {
        Ok(c) => return paren_arrow::start(src, state, q, false, (c.generic, c.definite)),
        Err(ParseError::Miss) => {}
        Err(e) => return failed(e),
    }
    match candidate(src, state.mode, q, true) {
        Ok(c) => paren_arrow::start(src, state, q, true, (c.generic, c.definite)),
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    match read(src, state.mode, q, false) {
        Ok(lead) => return body(state, q, lead, false),
        Err(ParseError::Miss) => {}
        Err(e) => return failed(e),
    }
    match read(src, state.mode, q, true) {
        Ok(lead) => body(state, q, lead, true),
        Err(ParseError::Miss) => delimited(src, state, q),
        Err(e) => failed(e),
    }
}

pub(super) fn finish(src: Input<'_, '_>, state: &mut Parser, head: &Head, reply: Reply) -> Step {
    match reply {
        Ok(x) => {
            let Some(item) = cursor::unpack(&x) else {
                return Step::Done(Ok(x));
            };
            let body = item.node;
            cursor::publish(
                state,
                Node {
                    span: Span {
                        start: head.start,
                        stop: body.span.stop,
                    },
                    context: head.context,
                    kind: Kind::SimpleArrow {
                        pos: head.pos,
                        modifier: head.modifier,
                        parameter_start: head.parameter_start,
                        parameter: head.parameter,
                        marker: head.marker,
                        body: body.id,
                    },
                },
                item.stop,
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, head.body_start),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const ARROW: Rule = Rule::Node(NodeRule::ArrowFunction);

    fn request(pos: usize) -> Request {
        Request {
            pos,
            depth: 64,
            context: Context {
                yield_context: true,
                allow_in: false,
                decorator: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn async_head_preserves_trivia_boundaries_and_outer_context() {
        let src = "p /*π*/ async /*a*/ x => await x, tail".as_bytes();
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(root)) = probe_incremental(src, &mut state, request(1), ARROW) else {
            panic!("expected an async arrow")
        };
        let node = state.node(root.id).unwrap();
        let Kind::SimpleArrow {
            pos,
            modifier: Some(modifier),
            parameter_start,
            parameter,
            marker,
            body,
        } = node.kind
        else {
            panic!("expected a modifier")
        };
        assert_eq!((root.span.start, root.span.stop), (9, 33));
        assert_eq!((pos, parameter_start), (1, 14));
        let modifier = state.node(modifier).unwrap();
        let parameter = state.node(parameter).unwrap();
        let marker = state.node(marker).unwrap();
        assert!(matches!(parameter.kind, Kind::SingleParameter(_)));
        assert!(matches!(modifier.kind, Kind::AsyncKeyword));
        assert!(matches!(marker.kind, Kind::EqualsGreaterThanToken));
        assert_eq!((modifier.span.start, modifier.span.stop), (9, 14));
        assert_eq!((parameter.span.start, parameter.span.stop), (21, 22));
        assert_eq!((marker.span.start, marker.span.stop), (23, 25));
        for part in [node, modifier, parameter, marker] {
            assert!(part.context.yield_context && !part.context.await_context);
        }
        let body = state.node(body).unwrap();
        assert!(matches!(body.kind, Kind::AwaitExpression(_)));
        assert!(body.context.await_context && !body.context.yield_context);
        assert!(body.context.decorator && !body.context.allow_in);
        assert_eq!(state.log.checkpoint(), 5);
        assert!(matches!(state.log.token(2).unwrap().kind, TokenKind::Arrow));
    }

    #[test]
    fn nested_arrows_clear_both_flags_for_the_conditional_body() {
        let src = b"x => y => y ? yield : await";
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(0);
        q.context.await_context = true;
        let Ok(Value::Node(root)) = probe_incremental(src, &mut state, q, ARROW) else {
            panic!("expected nested arrows")
        };
        assert_eq!(root.span.stop, src.len());
        let mut node = state.node(root.id).unwrap();
        for start in [0, 4] {
            let Kind::SimpleArrow {
                modifier: None,
                parameter_start,
                body,
                ..
            } = node.kind
            else {
                panic!("expected an ordinary arrow")
            };
            assert_eq!(parameter_start, start);
            node = state.node(body).unwrap();
            assert!(!node.context.await_context && !node.context.yield_context);
        }
        let Kind::ConditionalExpression(_, _, yes, _, no) = node.kind else {
            panic!("expected a conditional")
        };
        assert!(matches!(state.node(yes).unwrap().kind, Kind::Identifier));
        assert!(matches!(state.node(no).unwrap().kind, Kind::Identifier));
    }

    #[test]
    fn pending_in_a_head_or_nested_body_restores_the_live_prefix() {
        fn read(src: &[u8]) -> Rule {
            let mut state = Parser::empty(Mode::Tsx);
            let name = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut state, request(0), name).is_ok());
            let reply = suspend_declaration(src, &mut state, request(1), ARROW);
            let Err(StageError::Pending(target)) = reply else {
                panic!("expected a pending child")
            };
            assert_eq!(state.log.checkpoint(), 1);
            assert_eq!(state.log.token(0).unwrap().span.stop, 1);
            assert!(state.log.token(1).is_none());
            target
        }
        for src in [
            "p (x:T)=>{class C{}}",
            "p x=> (y): T => {class C{}}",
            "p async (x): T => {class C{}}",
            "p (x): x is T => {class C{}}",
            "p async <T,>(x:T)=>{class C{}}",
            "p async x => y => {class C{}}",
            "p async (x = y => {class C{}}) => x",
        ] {
            assert!(matches!(
                read(src.as_bytes()),
                Rule::Node(NodeRule::ExportedDeclaration)
            ));
        }
    }

    #[test]
    fn failed_attempts_leave_no_trace_but_body_errors_keep_the_marker() {
        fn read(src: &str, depth: usize) -> (ParseError, usize) {
            let mut state = Parser::empty(Mode::Ts);
            let mut q = request(0);
            q.depth = depth;
            let reply = probe_incremental(src.as_bytes(), &mut state, q, ARROW);
            let Err(StageError::Parse(error)) = reply else {
                panic!("expected a parser error for {src}")
            };
            (error, state.log.checkpoint())
        }
        for src in ["x /*", "async\nx=>x", "async x\n=>x", "yield=>x"] {
            assert!(matches!(read(src, 64), (ParseError::Miss, 0)));
        }
        assert!(matches!(read("x=>x", 2), (ParseError::Exhausted, 0)));
        assert!(matches!(read("x=>x", 3), (ParseError::Exhausted, 2)));
        assert!(matches!(
            read("x=>  ;", 64),
            (ParseError::SyntaxError { offset: 5 }, 2)
        ));
        assert!(matches!(
            read("x=> /*", 64),
            (
                ParseError::Lexical(LexError::UnterminatedComment { offset: 6 }),
                2
            )
        ));
    }
}
