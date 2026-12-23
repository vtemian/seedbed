use super::binding_element::Head as Item;
use super::{Frame, Reply, Step, failed};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Parsed, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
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
        Frame::PropertyRest(inner, state.log.checkpoint()),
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
        Frame::Shorthand(Head { child, saved, dots }, state.log.checkpoint()),
    )
}

fn renamed(head: Head) -> Step {
    Step::Call(
        Rule::Node(NodeRule::PropertyName),
        head.child,
        Frame::PropertyKey(head),
    )
}

fn init(head: Head, property: Option<Parsed>, name: Parsed) -> Step {
    let q = head.child;
    Step::Call(
        Rule::Node(NodeRule::Initializer),
        Request {
            pos: name.span.stop,
            ..q
        },
        Frame::BindingInit(Item {
            saved: head.saved,
            context: q.context,
            dots: head.dots,
            property,
            name,
        }),
    )
}

pub(super) fn shorthand(
    src: &[u8],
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
            init(head, None, name)
        }
        Err(StageError::Parse(ParseError::Miss)) => renamed(head),
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

pub(super) fn key(src: &[u8], state: &mut Parser, head: Head, reply: Reply) -> Step {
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
        Frame::PropertyTarget(head, property, pos),
    )
}

pub(super) fn target(
    state: &mut Parser,
    head: Head,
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
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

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
}
