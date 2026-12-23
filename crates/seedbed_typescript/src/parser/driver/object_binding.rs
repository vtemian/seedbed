use super::list::{self, Head};
use super::{Frame, Reply, Step, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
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
        Frame::ObjectBinding(head),
    )
}

pub(super) fn start(src: &[u8], state: &mut Parser, inner: Request) -> Step {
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

fn close(src: &[u8], state: &mut Parser, head: Head) -> Step {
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

fn separator(src: &[u8], state: &mut Parser, head: Head, item: Parsed) -> Step {
    match list::comma(src, state, head, item) {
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

pub(super) fn after_property(src: &[u8], state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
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
    use super::super::probe_incremental;
    use super::{NodeRule, Rule};
    use crate::full::{Context, Parser, Request, StageError};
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
        for src in ["{}", "{x}", "{", "{ /*"] {
            let src = src.as_bytes();
            let mut short = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src, &mut short, request(1), OBJECT),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src, &mut state, request(2), OBJECT),
                Err(StageError::Pending(Rule::Node(NodeRule::BindingProperty)))
            ));
            assert_eq!(state.log.checkpoint(), 0);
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
}
