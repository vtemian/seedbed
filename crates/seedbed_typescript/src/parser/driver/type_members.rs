use super::list::{self, Head};
use super::{Frame, Reply, SignatureFrame, Step, member_look, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::Mode;
use alloc::boxed::Box;

fn request(src: Input<'_, '_>, mode: Mode, head: Head) -> Step {
    let pos = head.items.span.stop;
    if member_look::ahead(src, mode, pos) {
        let child = Request {
            pos,
            depth: head.depth,
            context: head.context,
        };
        Step::Call(
            Rule::Node(NodeRule::TypeMember),
            child,
            Frame::Signatures(Box::new(SignatureFrame::TypeMembers(head))),
        )
    } else {
        Step::Done(Ok(Value::Items(head.items)))
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &Parser, inner: Request) -> Step {
    let span = Span {
        start: inner.pos,
        stop: inner.pos,
    };
    request(
        src,
        state.mode,
        list::begin(state.log.checkpoint(), inner, span),
    )
}

pub(super) fn after_item(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(item)) => request(
            src,
            state.mode,
            list::append(head, item, item.span.stop, false),
        ),
        Err(StageError::Parse(ParseError::Miss)) => Step::Done(Ok(Value::Items(head.items))),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{ItemsRule, Mode, NodeRule, ParseError, Rule};

    const LIST: Rule = Rule::Items(ItemsRule::TypeMemberList);
    const LITERAL: Rule = Rule::Node(NodeRule::TypeLiteral);

    fn request(pos: usize, depth: usize) -> Request {
        Request {
            pos,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn member_lookahead_does_not_consume_tokens_or_spend_depth() {
        for (src, pos) in [("", 0), (" }", 0), ("/*", 0), ("x key /*", 1), ("", 1)] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Items(items)) =
                probe_incremental(src.as_bytes(), &mut s, request(pos, 1), LIST)
            else {
                panic!("expected an empty list for {src}")
            };
            assert_eq!((items.span.start, items.span.stop), (pos, pos));
            assert!(items.values.is_empty() && !items.trailing_comma);
            assert_eq!(s.log.checkpoint(), 0);
        }
        for src in ["a;", "get", "<", "readonly [x]", "[", "x\ny"] {
            let mut s = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(0, 1), LIST),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
    }

    #[test]
    fn empty_type_literals_keep_inner_ranges_and_close_diagnostics() {
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(p)) = probe_incremental(b" { /* */ }", &mut s, request(0, 2), LITERAL)
        else {
            panic!("expected a type literal")
        };
        let Kind::TypeLiteral(items) = &s.node(p.id).unwrap().kind else {
            panic!("expected member list")
        };
        assert_eq!((p.span.start, p.span.stop), (1, 10));
        assert_eq!((items.span.start, items.span.stop), (2, 2));
        assert_eq!(s.log.checkpoint(), 2);
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"{ @", &mut s, request(0, 2), LITERAL),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 2 }))
        ));
        assert_eq!(s.log.checkpoint(), 1);
    }
}
