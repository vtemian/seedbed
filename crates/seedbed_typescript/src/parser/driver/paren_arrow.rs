use super::{Frame, Reply, Step, cursor, failed, missing_expression, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::parser::type_word::read_async_arrow_head;
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Lead {
    q: Request,
    saved: usize,
    is_async: bool,
    definite: bool,
}

pub(super) struct Head {
    lead: Lead,
    start: usize,
    modifier: Option<NodeId>,
    type_parameters: Option<Items>,
}

pub(super) struct Body {
    head: Head,
    parameters: Items,
    result: Option<NodeId>,
    marker: NodeId,
    stop: usize,
}

pub(super) enum Phase {
    Types(Head),
    Parameters(Head),
    Annotation(Head, Items, usize),
    Body(Body),
}

pub(super) fn rollback(state: &mut Parser, saved: usize) -> Step {
    state.log.rewind(saved);
    failed(ParseError::Miss)
}

fn reject(state: &mut Parser, lead: Lead, err: &StageError) -> Step {
    match *err {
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
        declaration_export: None,
        async_modifier: false,
        ..q.context
    };
    Step::Call(
        Rule::Delimited(DelimitedRule::ParenthesizedHead),
        Request { pos, context, ..q },
        Frame::ParenArrow(Box::new(Phase::Parameters(head))),
    )
}

fn before_types(head: Head, pos: usize, generic: bool) -> Step {
    if generic {
        let q = Request { pos, ..head.lead.q };
        Step::Call(
            Rule::Delimited(DelimitedRule::GenericArrowHead),
            q,
            Frame::ParenArrow(Box::new(Phase::Types(head))),
        )
    } else {
        parameters(head, pos)
    }
}

fn after_types(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: &Head,
    items: Items,
    pos: usize,
) -> Step {
    let next = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return reject(state, head.lead, &StageError::Parse(ParseError::Lexical(e))),
    };
    if next.kind != TokenKind::LeftParen {
        return reject(
            state,
            head.lead,
            &StageError::Parse(ParseError::SyntaxError {
                offset: next.span.start,
            }),
        );
    }
    parameters(
        Head {
            type_parameters: Some(items),
            ..*head
        },
        pos,
    )
}

pub(super) fn start(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    is_async: bool,
    (generic, definite): (bool, bool),
) -> Step {
    let lead = Lead {
        q,
        saved: state.log.checkpoint(),
        is_async,
        definite,
    };
    if is_async {
        match read_async_arrow_head(src, state, q) {
            Ok(kw) => before_types(
                Head {
                    lead,
                    start: kw.span.start,
                    modifier: Some(kw.id),
                    type_parameters: None,
                },
                kw.span.stop,
                generic,
            ),
            Err(e) => reject(state, lead, &StageError::Parse(e)),
        }
    } else {
        match scan(src, q.pos, Goal::Normal, state.mode) {
            Ok(t) => before_types(
                Head {
                    lead,
                    start: t.span.start,
                    modifier: None,
                    type_parameters: None,
                },
                q.pos,
                generic,
            ),
            Err(e) => reject(state, lead, &StageError::Parse(ParseError::Lexical(e))),
        }
    }
}

fn annotation(head: Head, parameters: Items, pos: usize) -> Step {
    Step::Call(
        Rule::Node(NodeRule::ReturnAnnotation),
        Request { pos, ..head.lead.q },
        Frame::ParenArrow(Box::new(Phase::Annotation(head, parameters, pos))),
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
        Frame::ParenArrow(Box::new(Phase::Body(input))),
    )
}

fn marker(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    parameters: Items,
    (result, pos): (Option<NodeId>, usize),
) -> Step {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return reject(state, head.lead, &StageError::Parse(ParseError::Lexical(e))),
    };
    if item.kind != TokenKind::Arrow {
        return reject(
            state,
            head.lead,
            &StageError::Parse(ParseError::SyntaxError {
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

pub(super) fn colon(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t.kind == TokenKind::Colon,
        Err(_) => false,
    }
}

fn needs_colon(input: &Body) -> bool {
    let lead = input.head.lead;
    !lead.definite && (!lead.q.context.allow_arrow_return && input.result.is_some())
}

fn finish(src: Input<'_, '_>, state: &mut Parser, input: Body, reply: Reply) -> Step {
    let lead = input.head.lead;
    match reply {
        Ok(x) => {
            let Some(item) = cursor::unpack(&x) else {
                return Step::Done(Ok(x));
            };
            let value = item.node;
            if needs_colon(&input) && !colon(src, state.mode, item.stop) {
                return rollback(state, lead.saved);
            }
            cursor::publish(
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
                        type_parameters: input.head.type_parameters,
                        parameters: input.parameters,
                        result: input.result,
                        marker: input.marker,
                        body: value.id,
                    },
                },
                item.stop,
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, input.stop),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Types(h) => match reply {
            Ok(Value::Delimited(span, ts)) => after_types(src, state, &h, ts, span.stop),
            Err(e) => reject(state, h.lead, &e),
            other => Step::Done(other),
        },
        Phase::Parameters(h) => match reply {
            Ok(Value::Delimited(span, ps)) => annotation(h, ps, span.stop),
            Err(e) => reject(state, h.lead, &e),
            other => Step::Done(other),
        },
        Phase::Annotation(h, ps, pos) => match reply {
            Ok(x) => match cursor::unpack(&x) {
                Some(t) => marker(src, state, h, ps, (Some(t.node.id), t.stop)),
                None => Step::Done(Ok(x)),
            },
            Err(StageError::Parse(ParseError::Miss)) => marker(src, state, h, ps, (None, pos)),
            Err(e) => reject(state, h.lead, &e),
        },
        Phase::Body(input) => finish(src, state, input, reply),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const ARROW: Rule = Rule::Node(NodeRule::ArrowFunction);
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

    #[test]
    fn async_arrow_keeps_the_outer_scope_on_the_modifier_and_marker() {
        let src = b"p async /*a*/ ( x, y, ) => await x, tail";
        let mut s = Parser::empty(Mode::Tsx);
        let mut q = request(64);
        q.pos = 1;
        let Ok(Value::Node(root)) = probe_incremental(src, &mut s, q, ARROW) else {
            panic!("expected an async arrow")
        };
        let node = s.node(root.id).unwrap();
        let Kind::ParenArrow {
            pos,
            modifier: Some(kw),
            type_parameters: None,
            ref parameters,
            result: None,
            marker,
            body,
        } = node.kind
        else {
            panic!("expected a parenthesized head")
        };
        assert_eq!((pos, root.span.start, root.span.stop), (1, 2, 34));
        assert_eq!((parameters.span.start, parameters.span.stop), (15, 21));
        assert!(parameters.trailing_comma);
        let kw = s.node(kw).unwrap();
        let marker = s.node(marker).unwrap();
        assert!(matches!(kw.kind, Kind::AsyncKeyword));
        assert!(matches!(marker.kind, Kind::EqualsGreaterThanToken));
        assert_eq!((marker.span.start, marker.span.stop), (24, 26));
        for part in [node, kw, marker] {
            assert!(part.context.yield_context && !part.context.await_context);
        }
        let body = s.node(body).unwrap();
        assert!(matches!(body.kind, Kind::AwaitExpression(_)));
        assert!(!body.context.allow_arrow_return);
        for part in [s.node(parameters.values[0]).unwrap(), body] {
            assert!(part.context.await_context && !part.context.yield_context);
            assert!(!part.context.allow_in);
        }
        assert_eq!(s.log.checkpoint(), 10);
        assert!(matches!(s.log.token(7).unwrap().kind, TokenKind::Arrow));
    }

    #[test]
    fn only_a_definite_head_resets_arrow_return_for_the_body() {
        for (src, definite) in [("(x)=>x", false), ("(x?)=>x", true)] {
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request(64);
            q.context.await_context = true;
            let Ok(Value::Node(root)) = probe_incremental(src.as_bytes(), &mut s, q, ARROW) else {
                panic!("expected {src}")
            };
            let Kind::ParenArrow {
                ref parameters,
                body,
                ..
            } = s.node(root.id).unwrap().kind
            else {
                panic!("expected an ordinary arrow")
            };
            let parameter = s.node(parameters.values[0]).unwrap().context;
            assert!(parameter.allow_arrow_return && parameter.parameter_outer_await);
            assert!(!parameter.await_context && !parameter.yield_context);
            let inner = s.node(body).unwrap().context;
            assert_eq!(inner.allow_arrow_return, definite);
            assert!(!inner.await_context && !inner.yield_context);
        }
    }

    #[test]
    fn failed_attempts_preserve_the_live_prefix_and_allow_grouping() {
        for text in [
            "p (x)",
            "p (x, y)",
            "p (x, ,)",
            "p async(x)",
            "p async (x) /*",
        ] {
            let src = text.as_bytes();
            let mut s = Parser::empty(Mode::Tsx);
            let name = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut s, request(1), name).is_ok());
            let mut q = request(64);
            q.pos = 1;
            assert!(matches!(
                probe_incremental(src, &mut s, q, ARROW),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 1);
            assert_eq!(s.log.token(0).unwrap().span.stop, 1);
            assert!(s.log.token(1).is_none());
        }
        let mut s = Parser::empty(Mode::Ts);
        let assign = Rule::Node(NodeRule::AssignmentExpression);
        let Ok(Value::Node(group)) = probe_incremental(b"(x)", &mut s, request(64), assign) else {
            panic!("expected a group")
        };
        assert!(matches!(
            s.node(group.id).unwrap().kind,
            Kind::ParenthesizedExpression(_)
        ));
        assert_eq!(s.log.checkpoint(), 3);
    }

    #[test]
    fn head_and_body_errors_follow_commitment() {
        fn read(src: &str, q: Request) -> Result<Value, StageError> {
            probe_incremental(src.as_bytes(), &mut Parser::empty(Mode::Tsx), q, ARROW)
        }
        let q = request(64);
        assert!(matches!(
            read("(x)=>x", request(3)),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            read("(x?)", q),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 4 }))
        ));
        assert!(matches!(
            read("(x)=> ;", q),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 6 }))
        ));
        assert!(matches!(
            read("(x)=> /*", q),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 8 }
            )))
        ));
        let definite = r"  \u0061sync (x?)=>x";
        let possible = r"a\u{73}ync (x)=>x";
        assert!(matches!(
            read(definite, q),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 2 }))
        ));
        assert!(matches!(
            read(possible, q),
            Err(StageError::Parse(ParseError::Miss))
        ));
        let mut probe = q;
        probe.context.type_probe = true;
        for text in [definite, possible] {
            assert!(read(text, probe).is_ok());
        }
    }
}

#[cfg(test)]
mod generic_tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const ARROW: Rule = Rule::Node(NodeRule::ArrowFunction);
    const HEAD: Rule = Rule::Delimited(DelimitedRule::GenericArrowHead);

    fn request(pos: usize) -> Request {
        Request {
            pos,
            depth: 64,
            context: Context {
                yield_context: true,
                allow_arrow_return: false,
                ..Context::root()
            },
        }
    }

    fn check_modifier(s: &Parser, id: crate::full::NodeId, kind: TokenKind) {
        let t = s.node(id).unwrap();
        let Kind::TypeParameter {
            modifiers: Some(ref mods),
            ..
        } = t.kind
        else {
            panic!("expected a modified type parameter")
        };
        assert!(t.context.yield_context && !t.context.await_context);
        let modifier = s.node(mods.values[0]).unwrap();
        assert!(matches!(modifier.kind, Kind::Modifier(k) if k == kind));
    }

    #[test]
    fn generic_types_keep_the_outer_context_and_their_own_list_span() {
        let text = "p async /*π*/ <const 𐐀, in U, out V,>(x,) => await x";
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(root)) =
                probe_incremental(text.as_bytes(), &mut s, request(1), ARROW)
            else {
                panic!("expected an async generic arrow")
            };
            let Kind::ParenArrow {
                modifier: Some(kw),
                type_parameters: Some(ref types),
                ref parameters,
                body,
                ..
            } = s.node(root.id).unwrap().kind
            else {
                panic!("expected both the type and value parameters")
            };
            assert_eq!((root.span.start, root.span.stop), (2, text.len()));
            assert!(matches!(s.node(kw).unwrap().kind, Kind::AsyncKeyword));
            assert_eq!(
                &text[types.span.start..types.span.stop],
                "const 𐐀, in U, out V,"
            );
            assert_eq!(&text[parameters.span.start..parameters.span.stop], "x,");
            assert!(types.trailing_comma && parameters.trailing_comma);
            assert_eq!(types.values.len(), 3);
            for (i, kind) in [TokenKind::KwConst, TokenKind::KwIn, TokenKind::KwOut]
                .into_iter()
                .enumerate()
            {
                check_modifier(&s, types.values[i], kind);
            }
            let body = s.node(body).unwrap();
            assert!(matches!(body.kind, Kind::AwaitExpression(_)));
            assert_eq!(body.context.allow_arrow_return, matches!(mode, Mode::Tsx));
            for part in [s.node(parameters.values[0]).unwrap(), body] {
                assert!(!part.context.yield_context && part.context.await_context);
            }
            assert_eq!(s.log.checkpoint(), 19);
        }
    }

    #[test]
    fn pending_types_restore_the_prefix_before_the_whole_arrow() {
        for (text, rule) in [
            ("p <T extends {[K in U]: V; get x(){class C{}}}>", HEAD),
            ("p <const T, U = {[K in V]: T; get x(){class C{}}}>", HEAD),
            (
                "p async <T extends {[K in U]: V; get x(){class C{}}}>(x)=>x",
                ARROW,
            ),
            ("p <T,>(x): {[K in U]: V; get x(){class C{}}} => x", ARROW),
            (
                "p <T,>(x)=>async <U = {[K in T]: U; get x(){class C{}}}>(y)=>y",
                ARROW,
            ),
        ] {
            for mode in [Mode::Ts, Mode::Tsx] {
                let mut s = Parser::empty(mode);
                let src = text.as_bytes();
                let name = Rule::Node(NodeRule::IdentifierReference);
                assert!(probe_incremental(src, &mut s, request(0), name).is_ok());
                let mut q = request(1);
                q.context.allow_arrow_return = true;
                assert!(matches!(
                    suspend_declaration(src, &mut s, q, rule),
                    Err(StageError::Pending(Rule::Node(
                        NodeRule::ExportedDeclaration
                    )))
                ));
                assert_eq!(s.log.checkpoint(), 1);
                assert_eq!(s.log.token(0).unwrap().span.stop, 1);
                assert!(s.log.token(1).is_none());
            }
        }
    }

    #[test]
    fn possible_generic_return_rewinds_without_the_conditional_colon() {
        let src = b"p <T,>(x): {[K in U]: V; get x(){class C{}}} => x";
        let mut s = Parser::empty(Mode::Ts);
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut s, request(0), name).is_ok());
        assert!(matches!(
            probe_incremental(src, &mut s, request(1), ARROW),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 1);
    }

    #[test]
    fn possible_heads_rewind_and_definite_heads_keep_the_error() {
        for (text, expected) in [
            ("p async <T,>(x)", Some(15)),
            ("p <T,,U>()=>x", Some(5)),
            (r"p a\u0073ync <T,>()=>0", Some(2)),
            ("p async <T, /*", None),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let src = text.as_bytes();
            let name = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut s, request(0), name).is_ok());
            assert!(matches!(
                probe_incremental(src, &mut s, request(1), ARROW),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 1);
            let mut s = Parser::empty(Mode::Tsx);
            let result = probe_incremental(src, &mut s, request(1), ARROW);
            if let Some(expected) = expected {
                assert!(matches!(
                    result,
                    Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected
                ));
            } else {
                assert!(matches!(
                    result,
                    Err(StageError::Parse(ParseError::Lexical(
                        LexError::UnterminatedComment { offset }
                    ))) if offset == src.len()
                ));
            }
        }
    }

    #[test]
    fn speculative_context_suppresses_the_escaped_async_diagnostic() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            let mut q = request(0);
            q.context.type_probe = true;
            assert!(matches!(
                probe_incremental(br"\u0061sync <T,>()=>0", &mut s, q, ARROW),
                Ok(Value::Node(_))
            ));
        }
    }
}
