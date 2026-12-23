use super::{Frame, Reply, Step, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Head {
    pub(super) saved: usize,
    pub(super) context: Context,
    pub(super) dots: Option<Parsed>,
    pub(super) property: Option<Parsed>,
    pub(super) name: Parsed,
}

pub(super) fn start(src: &[u8], state: &mut Parser, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::Comma {
        return Step::Call(
            Rule::Node(NodeRule::RestBinding),
            inner,
            Frame::BindingRest(inner, state.log.checkpoint()),
        );
    }
    let stop = item.span.stop;
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    let node = Node {
        span: Span {
            start: inner.pos,
            stop: inner.pos,
        },
        context: inner.context,
        kind: Kind::OmittedExpression,
    };
    match state.push(node) {
        Ok(omitted) => Step::Done(Ok(Value::At(omitted, stop))),
        Err(e) => failed(e),
    }
}

pub(super) fn after_rest(q: Request, saved: usize, reply: Reply) -> Step {
    let (child, dots) = match reply {
        Ok(Value::Node(rest)) => (
            Request {
                pos: rest.span.stop,
                ..q
            },
            Some(rest),
        ),
        Err(StageError::Parse(ParseError::Miss)) => (q, None),
        other => return Step::Done(other),
    };
    Step::Call(
        Rule::Node(NodeRule::BindingName),
        child,
        Frame::BindingName(child, saved, dots),
    )
}

pub(super) fn after_name(
    state: &mut Parser,
    q: Request,
    saved: usize,
    dots: Option<Parsed>,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(name)) => Step::Call(
            Rule::Node(NodeRule::Initializer),
            Request {
                pos: name.span.stop,
                ..q
            },
            Frame::BindingInit(Head {
                saved,
                context: q.context,
                dots,
                property: None,
                name,
            }),
        ),
        Err(StageError::Pending(rule)) => {
            state.log.rewind(saved);
            Step::Done(Err(StageError::Pending(rule)))
        }
        Err(StageError::Parse(ParseError::Miss)) => match dots {
            Some(_) => failed(ParseError::SyntaxError { offset: q.pos }),
            None => failed(ParseError::Miss),
        },
        other => Step::Done(other),
    }
}

fn wrap(state: &mut Parser, head: Head, init: Option<Parsed>) -> Step {
    let (begin, property_name) = match head.property {
        Some(key) => (key.span.start, Some(key.id)),
        None => (head.name.span.start, None),
    };
    let (start, dots) = match head.dots {
        Some(rest) => (rest.span.start, Some(rest.id)),
        None => (begin, None),
    };
    let (stop, initializer) = match init {
        Some(value) => (value.span.stop, Some(value.id)),
        None => (head.name.span.stop, None),
    };
    let node = Node {
        span: Span { start, stop },
        context: head.context,
        kind: Kind::BindingElement {
            dot_dot_dot_token: dots,
            property_name,
            name: head.name.id,
            initializer,
        },
    };
    publish(state, node)
}

pub(super) fn finish(state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(value)) => wrap(state, head, Some(value)),
        Err(StageError::Parse(ParseError::Miss)) => wrap(state, head, None),
        Err(StageError::Pending(rule)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(rule)))
        }
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use super::{Step, after_name};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value, parse_rest_binding};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};
    use core::mem::discriminant;

    const ELEMENT: Rule = Rule::Node(NodeRule::BindingElement);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn elision_keeps_the_entry_span_and_consumes_one_comma() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b" /* */ ,,";
        let Ok(Value::At(node, stop)) = probe_incremental(src, &mut state, request(1), ELEMENT)
        else {
            panic!("expected an elision")
        };
        assert_eq!((node.span.start, node.span.stop, stop), (0, 0, 8));
        assert!(matches!(
            state.node(node.id).unwrap().kind,
            Kind::OmittedExpression
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(state.log.token(0).unwrap().kind, TokenKind::Comma));
    }

    #[test]
    fn scan_precedes_rest_and_the_name_spends_another_depth() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(1), ELEMENT),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 2 }
            )))
        ));
        for depth in 0..3 {
            assert!(matches!(
                probe_incremental(b" x,", &mut state, request(depth), ELEMENT),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
        let Ok(Value::Node(node)) = probe_incremental(b" x,", &mut state, request(3), ELEMENT)
        else {
            panic!("expected an ordinary binding")
        };
        assert_eq!((node.span.start, node.span.stop), (1, 2));
        assert!(matches!(
            state.node(node.id).unwrap().kind,
            Kind::BindingElement {
                dot_dot_dot_token: None,
                property_name: None,
                name: _,
                initializer: None,
            }
        ));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn rest_and_initializer_extend_the_span_at_both_ends() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(4);
        q.context.yield_context = true;
        let Ok(Value::Node(item)) = probe_incremental(b" ...x=yield", &mut state, q, ELEMENT)
        else {
            panic!("expected a rest binding with initializer")
        };
        assert_eq!((item.span.start, item.span.stop), (1, 11));
        let Kind::BindingElement {
            dot_dot_dot_token: Some(dots),
            property_name: None,
            name,
            initializer: Some(init),
        } = state.node(item.id).unwrap().kind
        else {
            panic!("expected all three children")
        };
        assert!(matches!(
            state.node(dots).unwrap().kind,
            Kind::DotDotDotToken
        ));
        assert!(matches!(state.node(name).unwrap().kind, Kind::Identifier));
        assert!(matches!(
            state.node(init).unwrap().kind,
            Kind::YieldExpression(None, None)
        ));
        assert_eq!(state.log.checkpoint(), 4);
    }

    #[test]
    fn pending_name_or_initializer_restores_the_original_prefix() {
        for (src, expected) in [
            ("p ...{}", NodeRule::BindingProperty),
            ("p ...x=y", NodeRule::ArrowFunction),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let name = Rule::Node(NodeRule::BindingIdentifier);
            let src = src.as_bytes();
            assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
            let q = Request {
                pos: 1,
                ..request(4)
            };
            let Err(StageError::Pending(Rule::Node(target))) =
                probe_incremental(src, &mut state, q, ELEMENT)
            else {
                panic!("expected a pending child")
            };
            assert_eq!(discriminant(&target), discriminant(&expected));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(1).is_none());
        }
    }

    #[test]
    fn only_a_name_miss_after_rest_becomes_a_cut() {
        let mut state = Parser::empty(Mode::Ts);
        let miss = StageError::Parse(ParseError::Miss);
        assert!(matches!(
            after_name(&mut state, request(2), 0, None, Err(miss)),
            Step::Done(Err(StageError::Parse(ParseError::Miss)))
        ));
        let Ok(dots) = parse_rest_binding(b"... ]", &mut state, request(2)) else {
            panic!("expected a rest token")
        };
        let q = Request {
            pos: dots.span.stop,
            ..request(2)
        };
        let miss = StageError::Parse(ParseError::Miss);
        assert!(matches!(
            after_name(&mut state, q, 0, Some(dots), Err(miss)),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 3
            })))
        ));
    }
}
