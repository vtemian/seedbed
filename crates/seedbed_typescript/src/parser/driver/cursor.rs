use super::Step;
use crate::parser::dispatch::Value;
use crate::parser::full::{Node, Parsed, Parser};

#[derive(Clone, Copy)]
pub(super) struct Read {
    pub(super) node: Parsed,
    pub(super) stop: usize,
}

pub(super) fn unpack(value: &Value) -> Option<Read> {
    match value {
        Value::Node(node) => Some(Read {
            node: *node,
            stop: node.span.stop,
        }),
        Value::At(node, stop) => Some(Read {
            node: *node,
            stop: *stop,
        }),
        Value::Items(_)
        | Value::Delimited(..)
        | Value::Terminator(_)
        | Value::Access(_)
        | Value::Chain(_) => None,
    }
}

pub(super) fn done(item: Read) -> Step {
    if item.node.span.stop == item.stop {
        Step::Done(Ok(Value::Node(item.node)))
    } else {
        Step::Done(Ok(Value::At(item.node, item.stop)))
    }
}

pub(super) fn carry(next: Step, stop: usize) -> Step {
    match next {
        Step::Done(Ok(Value::Node(node))) => done(Read { node, stop }),
        other @ (Step::Call(..) | Step::Done(_)) => other,
    }
}

pub(super) fn publish(state: &mut Parser, node: Node, stop: usize) -> Step {
    carry(super::publish(state, node), stop)
}

#[cfg(test)]
mod tests {
    use super::{Node, Parser, Step, Value, carry, done, publish, unpack};
    use crate::full::{Context, Kind, StageError};
    use crate::{Mode, ParseError, Span};

    #[test]
    fn only_a_gap_requires_a_separate_position() {
        let mut state = Parser::empty(Mode::Ts);
        for stop in [3, 5] {
            let node = Node {
                kind: Kind::MissingTypeReference,
                span: Span { start: 3, stop: 3 },
                context: Context {
                    type_probe: true,
                    ..Context::root()
                },
            };
            let Step::Done(Ok(value)) = publish(&mut state, node, stop) else {
                panic!("expected a published reference")
            };
            let item = unpack(&value).unwrap();
            assert_eq!(item.stop, stop);
            assert_eq!(state.node(item.node.id).unwrap().span.stop, 3);
            assert_eq!(matches!(value, Value::Node(_)), stop == 3);
            assert_eq!(
                matches!(done(item), Step::Done(Ok(Value::At(_, 5)))),
                stop == 5
            );
        }
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn carrying_a_cursor_preserves_errors_and_existing_cursors() {
        let failure = Step::Done(Err(StageError::Parse(ParseError::TooLarge)));
        assert!(matches!(
            carry(failure, 9),
            Step::Done(Err(StageError::Parse(ParseError::TooLarge)))
        ));
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(id) = state.push(Node {
            span: Span { start: 1, stop: 2 },
            context: Context::root(),
            kind: Kind::Identifier,
        }) else {
            panic!("expected a child")
        };
        let value = Step::Done(Ok(Value::At(id, 4)));
        assert!(matches!(carry(value, 9), Step::Done(Ok(Value::At(_, 4)))));
    }
}
