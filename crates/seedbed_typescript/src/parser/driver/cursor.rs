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
        other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
    }
}

pub(super) fn publish(state: &mut Parser, node: Node, stop: usize) -> Step {
    carry(super::publish(state, node), stop)
}

#[cfg(test)]
mod tests {
    use super::super::{enter_plain as enter, probe_incremental, resume_plain as resume};
    use super::{Node, Parser, Step, Value, carry, done, publish, unpack};
    use crate::full::{Context, Kind, Request, StageError};
    use crate::{Mode, NodeRule, ParseError, Rule, Span};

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

    fn with_gap(text: &str, rule: NodeRule, state: &mut Parser) -> Step {
        let q = Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        };
        let src = text.as_bytes();
        let mut step = enter(src, state, q, Rule::Node(rule));
        let mut seen = false;
        while let Step::Call(target, child, frame) = step {
            let reply = probe_incremental(src, state, child, target);
            let next = match reply {
                Ok(Value::Node(n)) if src.get(n.span.stop..n.span.stop + 2) == Some(b" ~") => {
                    seen = true;
                    Ok(Value::At(n, n.span.stop + 2))
                }
                other => other,
            };
            step = resume(src, state, frame, next);
        }
        assert!(seen);
        step
    }

    #[test]
    fn typed_parameters_use_the_consumed_stop_for_their_own_range() {
        for (text, rule) in [
            ("T = number ~", NodeRule::TypeParameter),
            ("this: number ~", NodeRule::ThisParameter),
            ("x: number ~", NodeRule::Parameter),
            ("x = y ~", NodeRule::Parameter),
            ("infer V extends number ~", NodeRule::InferType),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let Step::Done(Ok(Value::Node(n))) = with_gap(text, rule, &mut s) else {
                panic!("expected a completed parameter in {text}")
            };
            assert_eq!(n.span.stop, text.len(), "{text}");
            assert_eq!(
                s.log.token(s.log.checkpoint() - 1).unwrap().span.stop,
                text.len() - 2
            );
        }
    }

    #[test]
    fn imports_and_jsdoc_returns_resume_after_the_child() {
        for (text, rule) in [
            ("import(number ~)", NodeRule::ImportTypeBody),
            ("function(): number ~", NodeRule::JsdocFunctionType),
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let Step::Done(Ok(Value::Node(n))) = with_gap(text, rule, &mut s) else {
                panic!("expected a completed type in {text}")
            };
            assert_eq!(n.span.stop, text.len(), "{text}");
            if let Kind::JsDocFunctionType(_, Some(child)) = s.node(n.id).unwrap().kind {
                assert_eq!(s.node(child).unwrap().span.stop, text.len() - 2);
            }
        }
    }

    fn assert_gap(text: &str, rule: NodeRule) {
        let mut s = Parser::empty(Mode::Ts);
        let Step::Done(Ok(Value::At(n, stop))) = with_gap(text, rule, &mut s) else {
            panic!("expected a separate cursor in {text}")
        };
        assert_eq!(stop, text.len(), "{text}");
        assert_eq!(n.span.stop, stop - 2, "{text}");
        assert_eq!(s.node(n.id).unwrap().span.stop, n.span.stop);
    }

    #[test]
    fn wrappers_carry_the_gap_beyond_their_own_tree_end() {
        assert_gap("...x ~", NodeRule::Property);
        assert_gap("...x ~", NodeRule::SpreadElement);
        assert_gap("k: x ~", NodeRule::AttributeEntry);
        assert_gap("x = y ~", NodeRule::BindingElement);
    }

    #[test]
    fn a_gap_between_real_elisions_still_requires_a_comma() {
        let mut s = Parser::empty(Mode::Tsx);
        let rule = NodeRule::ArrayBindingPattern;
        let Step::Done(Ok(Value::Node(n))) = with_gap("[,x ~,,]", rule, &mut s) else {
            panic!("expected an array pattern")
        };
        let Kind::ArrayBindingPattern(items) = &s.node(n.id).unwrap().kind else {
            panic!("expected an array pattern")
        };
        assert_eq!(items.values.len(), 3);
        assert!(items.trailing_comma);
        for (i, id) in items.values.iter().enumerate() {
            let child = s.node(*id).unwrap();
            assert_eq!(matches!(child.kind, Kind::OmittedExpression), i != 1);
        }
        assert_eq!(s.log.checkpoint(), 6);
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            with_gap("[x ~y]", rule, &mut s),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 4
            })))
        ));
    }

    #[test]
    fn assignment_scans_at_the_left_cursor_and_carries_the_right_cursor() {
        assert_gap("x ~", NodeRule::AssignmentExpression);
        assert_gap("x ~= y ~", NodeRule::AssignmentExpression);
        assert_gap("x + y ~", NodeRule::AssignmentExpression);
        assert_gap("x = y ~", NodeRule::AssignmentExpression);
    }

    #[test]
    fn conditional_arms_keep_their_own_consumed_ranges() {
        assert_gap("x ~", NodeRule::ConditionalExpression);
        assert_gap("x ~? y ~: z ~", NodeRule::ConditionalExpression);
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            with_gap("x? y ~", NodeRule::ConditionalExpression, &mut s),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 6
            })))
        ));
    }

    #[test]
    fn arrows_and_yield_end_their_tree_at_their_body() {
        assert_gap("x => y ~", NodeRule::ArrowFunction);
        assert_gap("(x) => y ~", NodeRule::ArrowFunction);
        assert_gap("(x): number ~=> y ~", NodeRule::ArrowFunction);
        assert_gap("yield x ~", NodeRule::YieldExpression);
    }

    #[test]
    fn binary_tails_scan_past_a_gap_and_carry_the_last_operand_cursor() {
        assert_gap("a ~+ b ~", NodeRule::Additive);
        assert_gap("a ~, b ~", NodeRule::Expression);
        assert_gap("a ~as number ~", NodeRule::Relational);
        assert_gap("a satisfies number ~as number ~", NodeRule::Relational);
        assert_gap("a as number ~+ b ~", NodeRule::Relational);
    }

    #[test]
    fn signatures_and_tuple_entries_propagate_the_type_cursor() {
        assert_gap("x is number ~", NodeRule::TypePredicate);
        assert_gap("asserts x is number ~", NodeRule::AssertsPredicate);
        assert_gap("() => number ~", NodeRule::FunctionType);
        assert_gap("new () => number ~", NodeRule::ConstructorType);
        assert_gap("...number ~", NodeRule::RestType);
        assert_gap("x: number ~", NodeRule::NamedTupleMember);
    }

    #[test]
    fn tuple_and_group_closing_tokens_extend_the_enclosing_range() {
        for (text, rule) in [
            ("(number ~)", NodeRule::ParenthesizedType),
            ("[number ~, string ~]", NodeRule::TupleType),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(with_gap(text, rule, &mut s),
                Step::Done(Ok(Value::Node(n))) if n.span.stop == text.len()));
        }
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
