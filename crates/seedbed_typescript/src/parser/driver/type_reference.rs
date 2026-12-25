use super::{Frame, Reply, Step, TypeFrame, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::entity::read_entity_name;
use crate::parser::full::{Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Head {
    pub(super) saved: usize,
    pub(super) inner: Request,
    pub(super) start: usize,
    pub(super) name: NodeId,
    pub(super) query: bool,
}

fn finish(state: &mut Parser, head: Head, stop: usize, args: Option<Items>) -> Step {
    let kind = if head.query {
        Kind::TypeQuery(head.name, args)
    } else {
        Kind::TypeReference(head.name, args)
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop,
            },
            context: head.inner.context,
            kind,
        },
    )
}

pub(super) fn after_arguments(state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, args)) => finish(state, head, span.stop, Some(args)),
        Err(StageError::Parse(ParseError::Miss)) => finish(state, head, head.inner.pos, None),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn attach(query: bool, item: &Token) -> bool {
    !item.preceding_line_break() && (!query || item.kind == TokenKind::Less)
}

pub(super) fn tail(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let next = match scan(src, head.inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if !attach(head.query, &next) {
        return finish(state, head, head.inner.pos, None);
    }
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeArguments),
        head.inner,
        Frame::Types(Box::new(TypeFrame::Attached(head))),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let saved = state.log.checkpoint();
    let (name, pos) = match read_entity_name(src, state, inner) {
        Ok(pair) => pair,
        Err(e) => return failed(e),
    };
    let head = Head {
        saved,
        inner: Request { pos, ..inner },
        start: name.span.start,
        name: name.id,
        query: false,
    };
    tail(src, state, head)
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, Goal, Mode, NodeRule, ParseError, Rule, TokenKind};

    const REFERENCE: Rule = Rule::Node(NodeRule::TypeReference);

    fn request(depth: usize, probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: probe,
                allow_conditional_type: false,
                ..Context::root()
            },
        }
    }

    #[test]
    fn qualification_and_type_dots_have_different_name_spans() {
        check_reference_spans(Mode::Ts);
        check_reference_spans(Mode::Tsx);
    }

    fn check_reference_spans(mode: Mode) {
        for (text, name, stop, count, trailing) in [
            (" A", 2, 2, None, false),
            (" A\n<never>", 2, 2, None, false),
            (" A.< >", 2, 6, Some(0), false),
            (" A.\n<number>", 2, 3, None, false),
            (" A.class<number,>", 8, 17, Some(1), true),
            (" A.π.<number,string>>=", 5, 21, Some(2), false),
        ] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(64, false), REFERENCE)
            else {
                panic!("expected a type reference in {text}")
            };
            assert_eq!((n.span.start, n.span.stop), (1, stop), "{text}");
            let node = s.node(n.id).unwrap();
            assert!(!node.context.allow_conditional_type);
            let Kind::TypeReference(key, ref args) = node.kind else {
                panic!("expected a reference")
            };
            let key = s.node(key).unwrap();
            assert_eq!(key.span.stop, name);
            assert_eq!(matches!(key.kind, Kind::QualifiedName { .. }), name > 2);
            assert_eq!(args.as_ref().map(|a| a.values.len()), count);
            if let Some(args) = args {
                assert_eq!(args.trailing_comma, trailing);
                let end = s.log.token(s.log.checkpoint() - 1).unwrap();
                assert!(matches!(end.kind, TokenKind::Greater));
                assert!(matches!(end.goal, Goal::TypeDelimiter));
                assert!(args.span.stop <= end.span.start);
                assert_eq!(end.span.stop, stop);
            }
        }
    }

    fn assert_missing_right(s: &Parser, key: crate::full::NodeId) {
        let Kind::QualifiedName { right, .. } = s.node(key).unwrap().kind else {
            panic!("expected a qualified name")
        };
        let span = s.node(right).unwrap().span;
        assert_eq!((span.start, span.stop), (2, 2));
    }

    #[test]
    fn missing_names_and_empty_arguments_preserve_holes_only_in_a_probe() {
        for (src, offset) in [("A. ;", 3), ("A.#x", 4), ("A<,>", 2), ("A<number", 8)] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(64, false), REFERENCE),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ));
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Node(n)) =
                probe_incremental(src.as_bytes(), &mut s, request(64, true), REFERENCE)
            else {
                panic!("expected probe recovery in {src}")
            };
            let Kind::TypeReference(key, ref args) = s.node(n.id).unwrap().kind else {
                panic!("expected a reference")
            };
            if src == "A. ;" {
                assert_eq!(n.span.stop, 2);
                assert_missing_right(&s, key);
            } else if src == "A<,>" {
                let list = args.as_ref().unwrap();
                assert!(list.trailing_comma);
                assert!(matches!(
                    s.node(list.values[0]).unwrap().kind,
                    Kind::MissingTypeReference
                ));
            } else {
                assert_eq!(n.span.stop, src.len());
            }
        }
    }

    #[test]
    fn depth_miss_lexical_and_pending_leave_the_correct_cursor() {
        let mut s = Parser::empty(Mode::Tsx);
        for (input, depth) in [("A", 4), ("A.B", 5)] {
            assert!(matches!(
                probe_incremental(
                    input.as_bytes(),
                    &mut s,
                    request(depth - 1, false),
                    REFERENCE
                ),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert!(
                probe_incremental(input.as_bytes(), &mut s, request(depth, false), REFERENCE)
                    .is_ok()
            );
        }
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(b";", &mut s, request(4, false), REFERENCE),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert!(matches!(
            probe_incremental(b"A. /*", &mut s, request(5, false), REFERENCE),
            Err(StageError::Parse(ParseError::Lexical(_)))
        ));
        let src = b"p A.B.<T>";
        let mut s = Parser::empty(Mode::Ts);
        let mut q = request(64, false);
        assert!(probe_incremental(src, &mut s, q, Rule::Node(NodeRule::BindingIdentifier)).is_ok());
        q.pos = 1;
        let Step::Call(Rule::Delimited(DelimitedRule::TypeArguments), child, frame) =
            enter(src, &mut s, q, REFERENCE)
        else {
            panic!("expected the arguments")
        };
        assert_eq!((child.pos, child.depth, s.log.checkpoint()), (6, 63, 5));
        assert!(!child.context.allow_conditional_type);
        let pending = Err(StageError::Pending(Rule::Node(NodeRule::TypeArgument)));
        assert!(matches!(
            resume(src, &mut s, frame, pending),
            Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::TypeArgument))))
        ));
        assert_eq!(s.log.checkpoint(), 1);
    }
}
