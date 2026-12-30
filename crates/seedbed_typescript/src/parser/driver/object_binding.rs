use super::list::{self, Head};
use super::{BindingFrame, Frame, Reply, Step, cursor, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

fn property(head: Head) -> Step {
    let child = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: Context {
            allow_in: true,
            ..head.context
        },
    };
    Step::Call(
        Rule::Node(NodeRule::BindingProperty),
        child,
        Frame::Bindings(BindingFrame::ObjectBinding(head)),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let left = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftBrace {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let span = left.span;
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    property(list::begin(saved, inner, span))
}

fn close(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let offset = head.items.span.stop;
    let right = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::RightBrace {
        return failed(ParseError::SyntaxError { offset });
    }
    let span = Span {
        start: head.start,
        stop: right.span.stop,
    };
    if let Err(e) = state.log.push(right) {
        return failed(e);
    }
    publish(
        state,
        Node {
            span,
            context: head.context,
            kind: Kind::ObjectBindingPattern(head.items),
        },
    )
}

fn separator(src: Input<'_, '_>, state: &mut Parser, head: Head, item: cursor::Read) -> Step {
    match list::comma_at(src, state, head, item.node, item.stop) {
        Ok(next) => {
            if next.items.trailing_comma {
                property(next)
            } else {
                close(src, state, next)
            }
        }
        Err(e) => failed(e),
    }
}

pub(super) fn after_property(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => separator(src, state, head, item),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => close(src, state, head),
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

#[cfg(test)]
pub(super) fn start_plain(src: &[u8], state: &mut Parser, inner: Request) -> Step {
    start(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        inner,
    )
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, resume_plain as resume, suspend_declaration};
    use super::{NodeRule, Rule, Step, start_plain as start};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, ParseError};

    const OBJECT: Rule = Rule::Node(NodeRule::ObjectBindingPattern);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn opening_brace_requires_a_real_property_attempt() {
        for (src, needed) in [("{}", 4), ("{x}", 3), ("{x,}", 4), ("{x:y}", 4)] {
            for depth in 0..needed {
                let mut short = Parser::empty(Mode::Ts);
                assert!(matches!(
                    probe_incremental(src.as_bytes(), &mut short, request(depth), OBJECT),
                    Err(StageError::Parse(ParseError::Exhausted))
                ));
            }
            let mut state = Parser::empty(Mode::Tsx);
            assert!(probe_incremental(src.as_bytes(), &mut state, request(needed), OBJECT).is_ok());
        }
    }

    #[test]
    fn a_mismatch_is_a_miss_before_the_brace_only() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b" []", &mut state, request(1), OBJECT),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert!(matches!(
            probe_incremental(b" /*", &mut state, request(1), OBJECT),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 3 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    fn with_shorthand(src: &[u8], state: &mut Parser, count: usize) -> Step {
        let mut inner = request(32);
        inner.context.allow_in = false;
        let mut step = start(src, state, inner);
        for _ in 0..count {
            let Step::Call(Rule::Node(NodeRule::BindingProperty), child, frame) = step else {
                panic!("expected a property call")
            };
            assert_eq!(child.depth, inner.depth);
            assert!(child.context.allow_in);
            let target = Rule::Node(NodeRule::BindingProperty);
            let reply = probe_incremental(src, state, child, target);
            step = resume(src, state, frame, reply);
        }
        step
    }

    fn finish_empty_slot(src: &[u8], state: &mut Parser, step: Step, cursor: usize) -> Step {
        let Step::Call(Rule::Node(NodeRule::BindingProperty), child, frame) = step else {
            panic!("expected a final property attempt")
        };
        assert_eq!(child.pos, cursor);
        let target = Rule::Node(NodeRule::BindingProperty);
        let reply = probe_incremental(src, state, child, target);
        resume(src, state, frame, reply)
    }

    #[test]
    fn only_a_comma_requests_another_property() {
        for (src, count, stop, trailing, tokens) in [
            (" { }", 0, 2, false, 2),
            (" { x }", 1, 4, false, 3),
            (" { x, }", 1, 5, true, 4),
            (" { x, y }", 2, 7, false, 5),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let src = src.as_bytes();
            let mut step = with_shorthand(src, &mut state, count);
            if count == 0 || trailing {
                step = finish_empty_slot(src, &mut state, step, stop);
            }
            let Step::Done(Ok(Value::Node(value))) = step else {
                panic!("expected a completed object pattern")
            };
            let parent = state.node(value.id).unwrap();
            let Kind::ObjectBindingPattern(items) = &parent.kind else {
                panic!("expected object items")
            };
            assert!(!parent.context.allow_in);
            assert_eq!((parent.span.start, parent.span.stop), (1, src.len()));
            assert_eq!((items.span.start, items.span.stop), (2, stop));
            assert_eq!(items.values.len(), count);
            assert_eq!(items.trailing_comma, trailing);
            assert_eq!(state.log.checkpoint(), tokens);
        }
    }

    #[test]
    fn missing_close_and_pending_after_comma_keep_distinct_cursors() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            with_shorthand(b"{x  y}", &mut state, 1),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 2
            })))
        ));
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"{x,[k=>{class C{}}]:v}";
        let Step::Call(target, child, frame) = with_shorthand(src, &mut state, 1) else {
            panic!("expected a property after the comma")
        };
        let reply = suspend_declaration(src, &mut state, child, target);
        let Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::ExportedDeclaration)))) =
            resume(src, &mut state, frame, reply)
        else {
            panic!("expected a pending computed expression")
        };
        assert_eq!(state.log.checkpoint(), 0);
    }
}
