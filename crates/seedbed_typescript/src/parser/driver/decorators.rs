use super::list::{self, Head};
use super::{Frame, Reply, Step, failed, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;

fn request(head: Head) -> Step {
    let child = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: head.context,
    };
    Step::Call(
        Rule::Node(NodeRule::Decorator),
        child,
        Frame::Decorators(head),
    )
}

pub(super) fn start(state: &Parser, inner: Request) -> Step {
    let start = Span {
        start: inner.pos,
        stop: inner.pos,
    };
    request(list::begin(state.log.checkpoint(), inner, start))
}

pub(super) fn after_item(state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(item)) => request(list::append(head, item, item.span.stop, false)),
        Err(StageError::Parse(ParseError::Miss)) => {
            if head.items.values.is_empty() {
                failed(ParseError::Miss)
            } else {
                Step::Done(Ok(Value::Items(head.items)))
            }
        }
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{ItemsRule, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const LIST: Rule = Rule::Items(ItemsRule::DecoratorList);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                allow_in: false,
                ..Context::root()
            },
        }
    }

    #[test]
    fn list_span_includes_leading_trivia_and_retains_each_decorator() {
        let src = b" @a /* */ @b() x";
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(Value::Items(items)) = probe_incremental(src, &mut state, request(64), LIST) else {
            panic!("expected decorators")
        };
        assert_eq!((items.span.start, items.span.stop), (0, 14));
        assert!(!items.trailing_comma);
        assert_eq!(items.values.len(), 2);
        for (id, span) in items.values.iter().zip([(1, 3), (10, 14)]) {
            let node = state.node(*id).unwrap();
            assert_eq!((node.span.start, node.span.stop), span);
            assert!(!node.context.decorator && !node.context.allow_in);
            let Kind::Decorator(child) = node.kind else {
                panic!("expected a decorator")
            };
            assert!(state.node(child).unwrap().context.decorator);
        }
        assert_eq!(state.log.checkpoint(), 6);
        for index in [0, 2] {
            assert!(matches!(
                state.log.token(index).unwrap().kind,
                TokenKind::At
            ));
        }
        assert_eq!(state.log.token(5).unwrap().span.stop, 14);
    }

    #[test]
    fn a_list_requires_a_first_child_and_reuses_depth_for_each_sibling() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"x", &mut state, request(1), LIST),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"x", &mut state, request(2), LIST),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        let src = b"@a @a @a @a @a @a @a @a @a @a @a @a @a @a @a @a @a @a";
        let Ok(Value::Items(items)) = probe_incremental(src, &mut state, request(16), LIST) else {
            panic!("expected all siblings")
        };
        assert_eq!(items.values.len(), 18);
        assert_eq!(items.span.stop, src.len());
        assert_eq!(state.log.checkpoint(), 36);
    }

    #[test]
    fn a_later_error_cannot_end_a_valid_prefix() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"@a @)", &mut state, request(64), LIST),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 4 }))
        ));
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"@a @/*", &mut state, request(64), LIST),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 6 }
            )))
        ));
    }

    #[test]
    fn pending_later_in_the_list_restores_the_original_prefix() {
        let src = b"p @a @d(z => {class C{}})";
        let mut state = Parser::empty(Mode::Tsx);
        let name = Rule::Node(NodeRule::BindingIdentifier);
        assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
        let mut q = request(64);
        q.pos = 1;
        assert!(matches!(
            suspend_declaration(src, &mut state, q, LIST),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert_eq!(state.log.token(0).unwrap().span.stop, 1);
        assert!(state.log.token(1).is_none());
    }
}
