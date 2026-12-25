use super::{Frame, Reply, Step, TypeFrame, cursor, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Shape {
    Rest,
    Named(Option<NodeId>, NodeId, Option<NodeId>),
}

#[derive(Clone, Copy)]
pub(super) struct Head {
    pub(super) saved: usize,
    pub(super) inner: Request,
    pub(super) start: usize,
    pub(super) shape: Shape,
}

fn finish(state: &mut Parser, head: Head, value: Parsed) -> Step {
    let kind = match head.shape {
        Shape::Rest => Kind::RestType(value.id),
        Shape::Named(dots, name, question) => Kind::NamedTupleMember {
            dots,
            name,
            question,
            ty: value.id,
        },
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop: value.span.stop,
            },
            context: head.inner.context,
            kind,
        },
    )
}

pub(super) fn after_operand(state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => cursor::carry(finish(state, head, item.node), item.stop),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.inner.pos,
        }),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn missing(state: &mut Parser, head: Head) -> Step {
    let pos = head.inner.pos;
    let hole = Node {
        span: Span {
            start: pos,
            stop: pos,
        },
        context: head.inner.context,
        kind: Kind::MissingTypeReference,
    };
    match state.push(hole) {
        Ok(value) => finish(state, head, value),
        Err(e) => failed(e),
    }
}

fn request(head: Head) -> Step {
    let child = match head.shape {
        Shape::Rest => NodeRule::Type,
        Shape::Named(..) => NodeRule::TupleElementType,
    };
    Step::Call(
        Rule::Node(child),
        head.inner,
        Frame::Types(Box::new(TypeFrame::TupleOperand(head))),
    )
}

fn boundary(kind: TokenKind) -> bool {
    kind == TokenKind::RightBracket || kind == TokenKind::Comma
}

pub(super) fn operand(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    if head.inner.context.type_probe {
        let item = match scan(src, head.inner.pos, Goal::Normal, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if boundary(item.kind) {
            return missing(state, head);
        }
    }
    request(head)
}

pub(super) fn rest(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let dots = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if dots.kind != TokenKind::Ellipsis {
        return failed(ParseError::Miss);
    }
    let head = Head {
        saved: state.log.checkpoint(),
        inner: Request {
            pos: dots.span.stop,
            ..inner
        },
        start: dots.span.start,
        shape: Shape::Rest,
    };
    if let Err(e) = state.log.push(dots) {
        return failed(e);
    }
    operand(src, state, head)
}

fn optional_node(state: &Parser, id: NodeId) -> Option<Node> {
    let Some(&Node {
        span,
        context,
        kind: Kind::JsDocNullableType(inner, true),
    }) = state.node(id)
    else {
        return None;
    };
    Some(Node {
        span,
        context,
        kind: Kind::OptionalType(inner),
    })
}

pub(super) fn after_optional(src: Input<'_, '_>, state: &mut Parser, reply: Reply) -> Step {
    let value = match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => item,
            None => return Step::Done(Ok(x)),
        },
        other => return Step::Done(other),
    };
    let Some(node) = optional_node(state, value.node.id) else {
        return cursor::done(value);
    };
    match scan(src, value.stop, Goal::Normal, state.mode) {
        Err(e) => failed(ParseError::Lexical(e)),
        Ok(_) => cursor::publish(state, node, value.stop),
    }
}

pub(super) fn optional(inner: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::Type),
        inner,
        Frame::Types(Box::new(TypeFrame::TupleOptional)),
    )
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule, TokenKind};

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
    fn tuple_element_type_tries_rest_before_optional() {
        let mut s = Parser::empty(Mode::Tsx);
        let rule = Rule::Node(NodeRule::TupleElementType);
        assert!(matches!(
            probe_incremental(b"/*", &mut s, request(2, false), rule),
            Err(StageError::Parse(ParseError::Lexical(_)))
        ));
        for (src, rest) in [("...string[]", true), ("number?", false)] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Node(n)) =
                probe_incremental(src.as_bytes(), &mut s, request(64, false), rule)
            else {
                panic!("expected a tuple element")
            };
            assert_eq!(n.span.stop, src.len());
            let kind = &s.node(n.id).unwrap().kind;
            assert_eq!(matches!(kind, Kind::RestType(_)), rest);
            assert_eq!(matches!(kind, Kind::OptionalType(_)), !rest);
        }
    }

    fn tuple<'a>(s: &'a mut Parser, src: &str, probe: bool) -> &'a crate::full::Items {
        let rule = Rule::Node(NodeRule::TupleType);
        let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), s, request(64, probe), rule)
        else {
            panic!("expected tuple in {src}")
        };
        assert_eq!(n.span.stop, src.len());
        let Kind::TupleType(ref items) = s.node(n.id).unwrap().kind else {
            panic!("expected a tuple")
        };
        items
    }

    #[test]
    fn only_a_top_level_postfix_nullable_becomes_optional() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            let text = "[number?, number | string?, (number | string)?, ...boolean[],]";
            let items = tuple(&mut s, text, false);
            assert!(items.trailing_comma);
            let [one, two, three, four] = items.values[..] else {
                panic!("expected four elements")
            };
            assert!(matches!(s.node(one).unwrap().kind, Kind::OptionalType(_)));
            let Kind::UnionType(ref members) = s.node(two).unwrap().kind else {
                panic!("expected a union")
            };
            assert!(matches!(
                s.node(members.values[1]).unwrap().kind,
                Kind::JsDocNullableType(_, true)
            ));
            let Kind::OptionalType(inner) = s.node(three).unwrap().kind else {
                panic!("expected an optional type")
            };
            assert!(matches!(
                s.node(inner).unwrap().kind,
                Kind::ParenthesizedType(_)
            ));
            assert!(matches!(s.node(four).unwrap().kind, Kind::RestType(_)));
        }
    }

    #[test]
    fn named_members_preserve_each_marker_and_operand() {
        let mut s = Parser::empty(Mode::Tsx);
        let text = "[ π /*a*/ ? : number, ...rest: string[], label: ...boolean[] ]";
        let [first, second, third] = tuple(&mut s, text, false).values[..] else {
            panic!("expected three named members")
        };
        for (i, id) in [first, second, third].into_iter().enumerate() {
            let node = s.node(id).unwrap();
            let Kind::NamedTupleMember {
                dots,
                name,
                question,
                ty,
            } = node.kind
            else {
                panic!("expected a named tuple member")
            };
            assert!(!node.context.allow_conditional_type);
            let name = s.node(name).unwrap();
            assert!(matches!(name.kind, Kind::Identifier));
            assert_eq!(node.span.stop, s.node(ty).unwrap().span.stop);
            if i == 0 {
                assert_eq!((name.span.start, name.span.stop), (2, 4));
                assert!(matches!(
                    s.node(question.unwrap()).unwrap().kind,
                    Kind::QuestionToken
                ));
            } else {
                assert!(question.is_none());
            }
            if i == 1 {
                assert!(matches!(
                    s.node(dots.unwrap()).unwrap().kind,
                    Kind::DotDotDotToken
                ));
            } else {
                assert!(dots.is_none());
            }
            assert_eq!(
                matches!(s.node(ty).unwrap().kind, Kind::RestType(_)),
                i == 2
            );
        }
    }

    #[test]
    fn probe_flattens_adjacent_items_and_synthesizes_missing_operands() {
        let mut s = Parser::empty(Mode::Ts);
        let [hole, number, string, label, rest] =
            tuple(&mut s, "[ , number string, x: , ... ]", true).values[..]
        else {
            panic!("expected five items")
        };
        assert!(matches!(
            s.node(hole).unwrap().kind,
            Kind::MissingTypeReference
        ));
        assert!(matches!(
            s.node(number).unwrap().kind,
            Kind::KeywordType(TokenKind::KwNumber)
        ));
        assert!(matches!(
            s.node(string).unwrap().kind,
            Kind::KeywordType(TokenKind::KwString)
        ));
        let Kind::NamedTupleMember { ty, .. } = s.node(label).unwrap().kind else {
            panic!("expected a named member")
        };
        let Kind::RestType(inner) = s.node(rest).unwrap().kind else {
            panic!("expected an unnamed rest")
        };
        for id in [ty, inner] {
            let n = s.node(id).unwrap();
            assert!(matches!(n.kind, Kind::MissingTypeReference));
            assert_eq!(n.span.start, n.span.stop);
        }
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(
                b"[number string]",
                &mut s,
                request(64, false),
                Rule::Node(NodeRule::TupleType)
            ),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 8 }))
        ));
    }

    #[test]
    fn lookahead_is_free_and_direct_named_read_spends_identifier_depth() {
        for (text, rule, depth) in [
            ("...]", NodeRule::RestType, 1),
            ("...]", NodeRule::TupleElementType, 2),
            ("...]", NodeRule::TupleElement, 3),
            ("x?:]", NodeRule::NamedTupleMember, 2),
            ("x?:]", NodeRule::TupleElement, 3),
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let read = |s: &mut Parser, d| {
                probe_incremental(text.as_bytes(), s, request(d, true), Rule::Node(rule))
            };
            assert!(matches!(
                read(&mut s, depth - 1),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert!(read(&mut s, depth).is_ok());
        }
        let mut s = Parser::empty(Mode::Ts);
        let named = Rule::Node(NodeRule::NamedTupleMember);
        assert!(matches!(
            probe_incremental(b"...x?", &mut s, request(2, false), named),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"...x? /*", &mut s, request(2, false), named),
            Err(StageError::Parse(ParseError::Lexical(_)))
        ));
    }

    #[test]
    fn operand_miss_is_cut_and_pending_rewinds_the_label() {
        let src = b"p ...x?: number";
        for miss in [false, true] {
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request(5, false);
            assert!(
                probe_incremental(src, &mut s, q, Rule::Node(NodeRule::BindingIdentifier)).is_ok()
            );
            q.pos = 1;
            let Step::Call(Rule::Node(NodeRule::TupleElementType), child, frame) =
                enter(src, &mut s, q, Rule::Node(NodeRule::NamedTupleMember))
            else {
                panic!("expected an operand")
            };
            assert_eq!((child.pos, child.depth, s.log.checkpoint()), (8, 4, 5));
            let e = if miss {
                StageError::Parse(ParseError::Miss)
            } else {
                StageError::Pending(Rule::Node(NodeRule::Type))
            };
            let result = resume(src, &mut s, frame, Err(e));
            if miss {
                assert!(matches!(
                    result,
                    Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                        offset: 8
                    })))
                ));
            } else {
                assert!(matches!(
                    result,
                    Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::Type))))
                ));
                assert_eq!(s.log.checkpoint(), 1);
            }
        }
    }
}
