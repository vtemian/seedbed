use super::binding_element::Head as Item;
use super::{BindingFrame, Frame, Reply, Step, failed};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, TokenKind};

pub(super) struct Head {
    child: Request,
    saved: usize,
    dots: Option<Parsed>,
}

pub(super) fn start(state: &Parser, inner: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::RestBinding),
        inner,
        Frame::Bindings(BindingFrame::PropertyRest(inner, state.log.checkpoint())),
    )
}

pub(super) fn after_rest(state: &Parser, q: Request, saved: usize, reply: Reply) -> Step {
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
        Rule::Node(NodeRule::BindingIdentifier),
        child,
        Frame::Bindings(BindingFrame::Shorthand(
            Head { child, saved, dots },
            state.log.checkpoint(),
        )),
    )
}

fn renamed(head: Head) -> Step {
    Step::Call(
        Rule::Node(NodeRule::PropertyName),
        head.child,
        Frame::Bindings(BindingFrame::PropertyKey(head)),
    )
}

fn init(head: &Head, property: Option<Parsed>, name: Parsed) -> Step {
    let q = head.child;
    Step::Call(
        Rule::Node(NodeRule::Initializer),
        Request {
            pos: name.span.stop,
            ..q
        },
        Frame::Bindings(BindingFrame::BindingInit(Item {
            saved: head.saved,
            context: q.context,
            dots: head.dots,
            property,
            name,
        })),
    )
}

pub(super) fn shorthand(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    after_dots: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(name)) => {
            if let Ok(t) = scan(src, name.span.stop, Goal::Normal, state.mode)
                && t.kind == TokenKind::Colon
            {
                state.log.rewind(after_dots);
                return renamed(head);
            }
            init(&head, None, name)
        }
        Err(StageError::Parse(ParseError::Miss)) => renamed(head),
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

pub(super) fn key(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    let property = match reply {
        Ok(Value::Node(property)) => property,
        Err(StageError::Parse(ParseError::Miss)) => {
            if head.dots.is_some() {
                return failed(ParseError::SyntaxError {
                    offset: head.child.pos,
                });
            }
            return failed(ParseError::Miss);
        }
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            return Step::Done(Err(StageError::Pending(target)));
        }
        other => return Step::Done(other),
    };
    let offset = property.span.stop;
    let colon = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if colon.kind != TokenKind::Colon {
        return failed(ParseError::SyntaxError { offset });
    }
    let pos = colon.span.stop;
    if let Err(e) = state.log.push(colon) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::BindingName),
        Request { pos, ..head.child },
        Frame::Bindings(BindingFrame::PropertyTarget(head, property, pos)),
    )
}

pub(super) fn target(
    state: &mut Parser,
    head: &Head,
    property: Parsed,
    offset: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(name)) => init(head, Some(property), name),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError { offset }),
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule, TokenKind};

    const PROPERTY: Rule = Rule::Node(NodeRule::BindingProperty);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn shorthand_uses_the_binding_context_and_one_child_depth() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b" await,", &mut state, request(1), PROPERTY),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let mut q = request(2);
        q.context.await_context = true;
        let Ok(Value::Node(p)) = probe_incremental(b" await,", &mut state, q, PROPERTY) else {
            panic!("expected a shorthand")
        };
        let Kind::BindingElement {
            dot_dot_dot_token: None,
            property_name: None,
            name,
            initializer: None,
        } = state.node(p.id).unwrap().kind
        else {
            panic!("expected only a binding name")
        };
        assert_eq!((p.span.start, p.span.stop), (1, 6));
        assert!(state.node(name).unwrap().context.await_context);
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn renamed_keys_keep_one_token_after_the_rest_prefix() {
        for (src, kind) in [
            (" ...k /* */ :y=yield", TokenKind::Identifier),
            (" ...class:y=yield", TokenKind::KwClass),
        ] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            let mut q = request(4);
            q.context.yield_context = true;
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, q, PROPERTY) else {
                panic!("expected a renamed binding")
            };
            let Kind::BindingElement {
                dot_dot_dot_token: Some(dots),
                property_name: Some(key),
                name,
                initializer: Some(init),
            } = state.node(p.id).unwrap().kind
            else {
                panic!("expected all four children")
            };
            assert_eq!((p.span.start, p.span.stop), (1, src.len()));
            assert!(matches!(
                state.node(dots).unwrap().kind,
                Kind::DotDotDotToken
            ));
            assert_eq!(state.node(key).unwrap().span.start, 4);
            assert_eq!(state.node(name).unwrap().span.stop, src.len() - 6);
            assert!(matches!(
                state.node(init).unwrap().kind,
                Kind::YieldExpression(None, None)
            ));
            assert_eq!(state.log.checkpoint(), 6);
            assert!(state.log.token(1).unwrap().kind == kind);
            assert!(matches!(state.log.token(2).unwrap().kind, TokenKind::Colon));
        }
    }

    #[test]
    fn rest_key_and_colon_commit_at_the_previous_token_end() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b" }", &mut state, request(3), PROPERTY),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        for (src, expected) in [(" ...  }", 4), ("class ,", 5), ("x:  ,", 2), ("...x: }", 5)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(3), PROPERTY),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected
            ));
        }
    }

    #[test]
    fn nested_patterns_allow_in_without_changing_the_property() {
        let src = b" k:{a:[x,,...r,],b,}";
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(12);
        q.context.allow_in = false;
        let Ok(Value::Node(p)) = probe_incremental(src, &mut state, q, PROPERTY) else {
            panic!("expected a nested binding")
        };
        let parent = state.node(p.id).unwrap();
        assert_eq!((p.span.start, p.span.stop), (1, src.len()));
        assert!(!parent.context.allow_in);
        let Kind::BindingElement { name, .. } = parent.kind else {
            panic!("expected a property")
        };
        let Kind::ObjectBindingPattern(fields) = &state.node(name).unwrap().kind else {
            panic!("expected an object target")
        };
        assert_eq!(fields.values.len(), 2);
        assert!(fields.trailing_comma);
        let field = state.node(fields.values[0]).unwrap();
        assert!(field.context.allow_in);
        let Kind::BindingElement { name, .. } = field.kind else {
            panic!("expected the first property")
        };
        let Kind::ArrayBindingPattern(items) = &state.node(name).unwrap().kind else {
            panic!("expected an array target")
        };
        assert_eq!(items.values.len(), 3);
        assert!(items.trailing_comma);
        assert_eq!(state.log.checkpoint(), 17);
    }

    #[test]
    fn pending_key_target_and_initializer_restore_the_prefix() {
        for src in [
            "p ...[x=>{class C{}}]:y",
            "p ...k:{[x=>{class C{}}]:y}",
            "p k:y=v=>{class C{}}",
            "p ...x=v=>{class C{}}",
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let src = src.as_bytes();
            let name = Rule::Node(NodeRule::BindingIdentifier);
            assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
            let mut q = request(32);
            q.pos = 1;
            assert!(matches!(
                suspend_declaration(src, &mut state, q, PROPERTY),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert_eq!(state.log.token(0).unwrap().span.stop, 1);
            assert!(state.log.token(1).is_none());
        }
    }
}
