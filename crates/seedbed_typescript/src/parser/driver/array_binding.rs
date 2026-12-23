use super::list::{self, Head};
use super::{Frame, Reply, Step, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

fn element(head: Head) -> Step {
    let child = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: Context {
            allow_in: true,
            ..head.context
        },
    };
    Step::Call(
        Rule::Node(NodeRule::BindingElement),
        child,
        Frame::ArrayBinding(head),
    )
}

pub(super) fn start(src: &[u8], state: &mut Parser, inner: Request) -> Step {
    let left = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftBracket {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let span = left.span;
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    element(list::begin(saved, inner, span))
}

fn append(head: Head, item: Parsed, stop: usize, trailing: bool) -> Step {
    element(list::append(head, item, stop, trailing))
}

fn separator(src: &[u8], state: &mut Parser, head: Head, item: Parsed) -> Step {
    let offset = item.span.stop;
    let next = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::Comma {
        let stop = next.span.stop;
        if let Err(e) = state.log.push(next) {
            return failed(e);
        }
        append(head, item, stop, true)
    } else if next.kind == TokenKind::RightBracket {
        append(head, item, offset, false)
    } else {
        failed(ParseError::SyntaxError { offset })
    }
}

fn close(src: &[u8], state: &mut Parser, head: Head) -> Step {
    let offset = head.items.span.stop;
    let right = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::RightBracket {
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
            kind: Kind::ArrayBindingPattern(head.items),
        },
    )
}

pub(super) fn after_element(src: &[u8], state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::At(item, stop)) => append(head, item, stop, true),
        Ok(Value::Node(item)) => separator(src, state, head, item),
        Err(StageError::Parse(ParseError::Miss)) => close(src, state, head),
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, resume};
    use super::{NodeRule, Rule, Step, start};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, ParseError, TokenKind};
    use core::mem::discriminant;

    const ARRAY: Rule = Rule::Node(NodeRule::ArrayBindingPattern);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn closing_bracket_still_requires_an_element_attempt() {
        for src in ["[]", "[,]", "[x]", "[x,]"] {
            for depth in 0..4 {
                let mut state = Parser::empty(Mode::Ts);
                assert!(matches!(
                    probe_incremental(src.as_bytes(), &mut state, request(depth), ARRAY),
                    Err(StageError::Parse(ParseError::Exhausted))
                ));
            }
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(4), ARRAY),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ObjectBindingPattern
                )))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
    }

    #[test]
    fn pending_inside_a_list_restores_the_live_prefix() {
        for (src, pending) in [
            ("p [x,,...[y]]", NodeRule::ObjectBindingPattern),
            ("p [x, {k:v}]", NodeRule::ObjectBindingPattern),
            ("p [x,,y=v]", NodeRule::ArrowFunction),
        ] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Ts);
            let name = Rule::Node(NodeRule::BindingIdentifier);
            assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
            let q = Request {
                pos: 1,
                ..request(7)
            };
            let Err(StageError::Pending(Rule::Node(target))) =
                probe_incremental(src, &mut state, q, ARRAY)
            else {
                panic!("expected a pending child")
            };
            assert_eq!(discriminant(&target), discriminant(&pending));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(matches!(
                state.log.token(0).unwrap().kind,
                TokenKind::Identifier
            ));
            assert!(state.log.token(1).is_none());
        }
    }

    #[test]
    fn opener_misses_and_committed_errors_use_the_entry_cursors() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b" {}", &mut state, request(1), ARRAY),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"[x  y]", &mut state, request(4), ARRAY),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 2 }))
        ));
        assert!(matches!(
            probe_incremental(b"[/*", &mut state, request(2), ARRAY),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 3 }
            )))
        ));
        let Step::Call(_, _, frame) = start(b"[ !", &mut state, request(3)) else {
            panic!("expected a child")
        };
        let miss = StageError::Parse(ParseError::Miss);
        assert!(matches!(
            resume(b"[ !", &mut state, frame, Err(miss)),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 1
            })))
        ));
    }

    #[test]
    fn a_final_child_miss_closes_the_list_in_the_outer_context() {
        for (src, count, stop, trailing, tokens) in [
            (" [ ]", 0, 2, false, 2),
            (" [ , ]", 1, 4, true, 3),
            (" [ x ]", 1, 4, false, 3),
            (" [ ,x, ...y, ]", 3, 12, true, 8),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let src = src.as_bytes();
            let mut inner = request(3);
            inner.context.allow_in = false;
            let mut step = start(src, &mut state, inner);
            for i in 0..=count {
                let Step::Call(Rule::Node(NodeRule::BindingElement), child, frame) = step else {
                    panic!("expected another binding element call")
                };
                assert_eq!(child.depth, inner.depth);
                assert!(child.context.allow_in);
                let answer = if i == count {
                    assert_eq!(child.pos, stop);
                    Err(StageError::Parse(ParseError::Miss))
                } else {
                    let target = Rule::Node(NodeRule::BindingElement);
                    probe_incremental(src, &mut state, child, target)
                };
                step = resume(src, &mut state, frame, answer);
            }
            let Step::Done(Ok(Value::Node(value))) = step else {
                panic!("expected a complete binding pattern")
            };
            let parent = state.node(value.id).unwrap();
            assert!(!parent.context.allow_in);
            assert_eq!((parent.span.start, parent.span.stop), (1, src.len()));
            let Kind::ArrayBindingPattern(items) = &parent.kind else {
                panic!("expected array items")
            };
            assert_eq!((items.span.start, items.span.stop), (2, stop));
            assert_eq!(items.trailing_comma, trailing);
            assert_eq!(items.values.len(), count);
            assert_eq!(state.log.checkpoint(), tokens);
        }
    }
}
