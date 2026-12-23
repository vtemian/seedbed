use super::{Frame, Reply, Step, TypeFrame, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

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
        Ok(Value::Node(n)) => finish(state, head, n),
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
        Frame::Types(TypeFrame::TupleOperand(head)),
    )
}

fn boundary(kind: TokenKind) -> bool {
    kind == TokenKind::RightBracket || kind == TokenKind::Comma
}

pub(super) fn operand(src: &[u8], state: &mut Parser, head: Head) -> Step {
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

pub(super) fn rest(src: &[u8], state: &mut Parser, inner: Request) -> Step {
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

pub(super) fn after_optional(src: &[u8], state: &mut Parser, reply: Reply) -> Step {
    let value = match reply {
        Ok(Value::Node(n)) => n,
        other => return Step::Done(other),
    };
    let Some(node) = optional_node(state, value.id) else {
        return Step::Done(Ok(Value::Node(value)));
    };
    match scan(src, value.span.stop, Goal::Normal, state.mode) {
        Err(e) => failed(ParseError::Lexical(e)),
        Ok(_) => publish(state, node),
    }
}

pub(super) fn optional(inner: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::Type),
        inner,
        Frame::Types(TypeFrame::TupleOptional),
    )
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter, probe_incremental, resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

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
