use super::{Frame, Reply, StatementFrame, Step, assignment, cursor, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Bang,
    Annotation,
    Initializer,
}

pub(super) struct Head {
    saved: usize,
    q: Request,
    binding: Parsed,
    bang: Option<NodeId>,
    ty: Option<NodeId>,
}

pub(super) fn start(state: &Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    Step::Call(
        Rule::Node(NodeRule::BindingName),
        q,
        Frame::Statements(StatementFrame::VariableName(saved, q)),
    )
}

fn field(head: Head, phase: Phase) -> Step {
    let target = match phase {
        Phase::Bang => NodeRule::DefiniteAssignment,
        Phase::Annotation => NodeRule::Annotation,
        Phase::Initializer => NodeRule::Initializer,
    };
    Step::Call(
        Rule::Node(target),
        head.q,
        Frame::Statements(StatementFrame::DeclaratorField(head, phase)),
    )
}

pub(super) fn after_name(state: &Parser, saved: usize, q: Request, reply: Reply) -> Step {
    let binding = match reply {
        Ok(Value::Node(binding)) => binding,
        other => return Step::Done(other),
    };
    let head = Head {
        saved,
        q: Request {
            pos: binding.span.stop,
            ..q
        },
        binding,
        bang: None,
        ty: None,
    };
    if q.context.allow_in && assignment::left_hand_side(state, binding.id) {
        field(head, Phase::Bang)
    } else {
        field(head, Phase::Annotation)
    }
}

fn advance(state: &mut Parser, mut head: Head, phase: Phase, item: Option<NodeId>) -> Step {
    match phase {
        Phase::Bang => {
            head.bang = item;
            field(head, Phase::Annotation)
        }
        Phase::Annotation => {
            head.ty = item;
            field(head, Phase::Initializer)
        }
        Phase::Initializer => publish(
            state,
            Node {
                span: Span {
                    start: head.binding.span.start,
                    stop: head.q.pos,
                },
                context: head.q.context,
                kind: Kind::VariableDeclaration {
                    name: head.binding.id,
                    bang: head.bang,
                    ty: head.ty,
                    init: item,
                },
            },
        ),
    }
}

pub(super) fn after_field(state: &mut Parser, mut head: Head, phase: Phase, reply: Reply) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => advance(state, head, phase, None),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        Err(e) => Step::Done(Err(e)),
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => {
                head.q.pos = item.stop;
                advance(state, head, phase, Some(item.node.id))
            }
            None => Step::Done(Ok(x)),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const RULE: Rule = Rule::Node(NodeRule::VariableDeclaration);

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        }
    }

    #[test]
    fn declarator_attaches_all_four_fields_and_stops_before_a_comma() {
        let src = b"  x!: number = 1 , y";
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(p)) = probe_incremental(src, &mut s, request(), RULE) else {
                panic!("expected a variable declaration")
            };
            assert_eq!((p.span.start, p.span.stop), (2, 16));
            let Kind::VariableDeclaration {
                name,
                bang: Some(bang),
                ty: Some(ty),
                init: Some(init),
            } = s.node(p.id).unwrap().kind
            else {
                panic!("expected the declaration's name, assertion, type and initializer")
            };
            assert!(matches!(s.node(name).unwrap().kind, Kind::Identifier));
            assert!(matches!(s.node(bang).unwrap().kind, Kind::ExclamationToken));
            assert_eq!(s.node(ty).unwrap().span.stop, 12);
            assert_eq!(s.node(init).unwrap().span.start, 15);
            assert_eq!(s.log.checkpoint(), 6);
        }
    }

    #[test]
    fn definite_assignment_is_only_available_to_an_identifier_on_the_same_line() {
        for (src, allow_in, stop) in [
            ("x\n!", true, 1),
            ("x!", false, 1),
            ("[x]!", true, 3),
            ("{x}!", true, 3),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request();
            q.context.allow_in = allow_in;
            let Ok(Value::Node(p)) = probe_incremental(src.as_bytes(), &mut s, q, RULE) else {
                panic!("expected a binding")
            };
            assert_eq!(p.span.stop, stop);
            assert!(matches!(
                s.node(p.id).unwrap().kind,
                Kind::VariableDeclaration { bang: None, .. }
            ));
        }
    }

    #[test]
    fn declaration_stop_uses_the_cursor_of_the_last_child() {
        let src = b"x = a as .b,";
        let mut s = Parser::empty(Mode::Ts);
        let mut q = request();
        q.context.type_probe = true;
        let Ok(Value::Node(p)) = probe_incremental(src, &mut s, q, RULE) else {
            panic!("expected a recovered initializer")
        };
        let Kind::VariableDeclaration { init: Some(i), .. } = s.node(p.id).unwrap().kind else {
            panic!("expected initializer")
        };
        assert_eq!(p.span.stop, 11);
        assert_eq!(s.node(i).unwrap().span.stop, 8);
    }

    #[test]
    fn absent_and_exhausted_binding_names_propagate() {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b",", &mut s, request(), RULE),
            Err(StageError::Parse(ParseError::Miss))
        ));
        let q = Request {
            depth: 1,
            ..request()
        };
        assert!(matches!(
            probe_incremental(b"x", &mut s, q, RULE),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
}
