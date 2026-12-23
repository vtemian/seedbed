use super::list::{self, Head};
use super::{Frame, Reply, Step, failed};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Owner {
    Properties,
    Arguments,
}

fn request(owner: Owner, head: Head) -> Step {
    let target = match owner {
        Owner::Properties => NodeRule::Property,
        Owner::Arguments => NodeRule::Argument,
    };
    let child = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: head.context,
    };
    Step::Call(Rule::Node(target), child, Frame::Comma(owner, head))
}

fn next(src: &[u8], mode: Mode, owner: Owner, head: Head) -> Step {
    if matches!(owner, Owner::Properties) {
        let item = match scan(src, head.items.span.stop, Goal::Normal, mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if item.kind == TokenKind::At {
            return failed(ParseError::SyntaxError {
                offset: item.span.start,
            });
        }
    }
    request(owner, head)
}

pub(super) fn properties(src: &[u8], state: &Parser, inner: Request) -> Step {
    let start = Span {
        start: inner.pos,
        stop: inner.pos,
    };
    let head = list::begin(state.log.checkpoint(), inner, start);
    next(src, state.mode, Owner::Properties, head)
}

pub(super) fn arguments(src: &[u8], state: &mut Parser, inner: Request) -> Step {
    let left = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftParen {
        return failed(ParseError::Miss);
    }
    let head = list::begin(state.log.checkpoint(), inner, left.span);
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    next(src, state.mode, Owner::Arguments, head)
}

fn close(src: &[u8], state: &mut Parser, head: Head) -> Step {
    let offset = head.items.span.stop;
    let right = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::RightParen {
        return failed(ParseError::SyntaxError { offset });
    }
    let span = Span {
        start: head.start,
        stop: right.span.stop,
    };
    if let Err(e) = state.log.push(right) {
        return failed(e);
    }
    Step::Done(Ok(Value::Delimited(span, head.items)))
}

fn finish(src: &[u8], state: &mut Parser, owner: Owner, head: Head) -> Step {
    match owner {
        Owner::Properties => Step::Done(Ok(Value::Items(head.items))),
        Owner::Arguments => close(src, state, head),
    }
}

pub(super) fn after_item(
    src: &[u8],
    state: &mut Parser,
    owner: Owner,
    head: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(item)) => {
            let after = match list::comma(src, state, head, item) {
                Ok(updated) => updated,
                Err(e) => return failed(e),
            };
            if after.items.trailing_comma {
                next(src, state.mode, owner, after)
            } else {
                finish(src, state, owner, after)
            }
        }
        Err(StageError::Parse(ParseError::Miss)) => finish(src, state, owner, head),
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, ItemsRule, LexError, Mode, ParseError, Rule, TokenKind};

    const ARGUMENTS: Rule = Rule::Delimited(DelimitedRule::Arguments);
    const PROPERTIES: Rule = Rule::Items(ItemsRule::PropertyList);

    fn generator(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                yield_context: true,
                allow_in: false,
                decorator: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn properties_validate_the_next_token_before_calling_each_child() {
        for (text, depth, at) in [(" /*π*/ @x", 1, 8), ("...yield, /*π*/ @x", 4, 17)] {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut state, generator(depth), PROPERTIES),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == at
            ));
        }
        for (text, depth) in [("/*", 1), ("...yield, /*", 4)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut state, generator(depth), PROPERTIES),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset }
                ))) if offset == text.len()
            ));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"}", &mut state, generator(1), PROPERTIES),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let mut q = generator(1);
        q.pos = 7;
        assert!(matches!(
            probe_incremental(b"", &mut state, q, PROPERTIES),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::InvalidPosition { offset: 7 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn arguments_scan_the_opener_and_delegate_the_first_inner_read() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"x", &mut state, generator(1), ARGUMENTS),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert!(matches!(
            probe_incremental(b"/*", &mut state, generator(1), ARGUMENTS),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 2 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        for depth in [1, 2] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b"(/*", &mut state, generator(depth), ARGUMENTS),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"(/*", &mut state, generator(3), ARGUMENTS),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 3 }
            )))
        ));
    }

    #[test]
    fn arguments_keep_both_ranges_and_apply_the_argument_scope() {
        let src = b" (yield, ...yield, yield )!";
        let mut short = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(src, &mut short, generator(4), ARGUMENTS),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(Value::Delimited(span, items)) =
            probe_incremental(src, &mut state, generator(5), ARGUMENTS)
        else {
            panic!("expected arguments")
        };
        assert_eq!((span.start, span.stop), (1, 26));
        assert_eq!((items.span.start, items.span.stop), (2, 24));
        assert_eq!(items.values.len(), 3);
        assert!(!items.trailing_comma);
        for (index, start, stop) in [(0, 2, 7), (1, 9, 17), (2, 19, 24)] {
            let node = state.node(items.values[index]).unwrap();
            assert_eq!((node.span.start, node.span.stop), (start, stop));
            assert!(node.context.allow_in && !node.context.decorator);
            assert_eq!(matches!(node.kind, Kind::SpreadElement(_)), index == 1);
        }
        assert_eq!(state.log.checkpoint(), 8);
        assert!(matches!(
            state.log.token(0).unwrap().kind,
            TokenKind::LeftParen
        ));
        assert!(matches!(
            state.log.token(7).unwrap().kind,
            TokenKind::RightParen
        ));
    }

    #[test]
    fn properties_stop_before_the_first_non_comma_and_keep_the_outer_scope() {
        for text in [
            " ...yield, ...yield   }",
            " ...yield, ...yield ;",
            " ...yield, ...yield",
        ] {
            let src = text.as_bytes();
            let mut short = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src, &mut short, generator(3), PROPERTIES),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Items(items)) =
                probe_incremental(src, &mut state, generator(4), PROPERTIES)
            else {
                panic!("expected bare properties")
            };
            assert_eq!((items.span.start, items.span.stop), (0, 19));
            assert_eq!(items.values.len(), 2);
            assert!(!items.trailing_comma);
            for (index, start, stop) in [(0, 1, 9), (1, 11, 19)] {
                let node = state.node(items.values[index]).unwrap();
                assert_eq!((node.span.start, node.span.stop), (start, stop));
                assert!(node.context.decorator && !node.context.allow_in);
                assert!(matches!(node.kind, Kind::SpreadAssignment(_)));
            }
            assert_eq!(state.log.checkpoint(), 5);
        }
    }
}
