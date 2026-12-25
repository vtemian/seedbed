use super::{Frame, Reply, Step, TypeFrame, annotation, failed, pending, publish, type_operator};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Head {
    child: Request,
    start: usize,
    saved: usize,
    question: bool,
}

fn unknown(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Comma
            | TokenKind::RightBrace
            | TokenKind::RightParen
            | TokenKind::Greater
            | TokenKind::Equal
            | TokenKind::Bar
    )
}

fn question_hole(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::RightBracket | TokenKind::Colon)
}

fn reference(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwKeyof
            | TokenKind::KwReadonly
            | TokenKind::KwUnique
            | TokenKind::KwInfer
            | TokenKind::KwNew
    )
}

fn finish(state: &mut Parser, head: Head, n: Parsed) -> Step {
    let kind = if head.question {
        Kind::JsDocNullableType(n.id, false)
    } else {
        Kind::JsDocNonNullableType(n.id, false)
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop: n.span.stop,
            },
            context: head.child.context,
            kind,
        },
    )
}

fn finish_at(state: &mut Parser, head: Head, n: Parsed, cursor: usize) -> Step {
    match finish(state, head, n) {
        Step::Done(Ok(Value::Node(outer))) => Step::Done(Ok(Value::At(outer, cursor))),
        other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
    }
}

fn missing(state: &mut Parser, head: Head) -> Step {
    match annotation::missing(state, head.child) {
        Step::Done(Ok(Value::Node(n))) => finish(state, head, n),
        other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
    }
}

fn request(head: Head, kind: NodeRule, retry: bool) -> Step {
    Step::Call(
        Rule::Node(kind),
        head.child,
        Frame::Types(Box::new(TypeFrame::DocOperand(head, retry))),
    )
}

pub(super) fn after_operand(state: &mut Parser, head: Head, retry: bool, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(n)) => finish(state, head, n),
        Ok(Value::At(n, cursor)) => finish_at(state, head, n, cursor),
        Err(StageError::Parse(ParseError::Miss)) => {
            if retry {
                request(head, NodeRule::PrimaryType, false)
            } else {
                failed(ParseError::SyntaxError {
                    offset: head.child.pos,
                })
            }
        }
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn nullable_child(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let pos = head.child.pos;
    if head.child.context.type_probe {
        let next = match scan(src, pos, Goal::Normal, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if question_hole(next.kind) {
            return missing(state, head);
        }
    }
    request(head, NodeRule::Type, false)
}

fn question(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let pos = head.child.pos;
    let item = match scan(src, pos, Goal::TypeDelimiter, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if unknown(item.kind) {
        return publish(
            state,
            Node {
                span: Span {
                    start: head.start,
                    stop: pos,
                },
                context: head.child.context,
                kind: Kind::JsDocUnknownType,
            },
        );
    }
    nullable_child(src, state, head)
}

fn bang_child(src: Input<'_, '_>, mode: Mode, head: Head) -> Step {
    let pos = head.child.pos;
    let item = match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if reference(item.kind) {
        request(head, NodeRule::TypeReference, true)
    } else {
        request(head, NodeRule::PrimaryType, false)
    }
}

fn bang(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let pos = head.child.pos;
    if head.child.context.type_probe {
        let next = match scan(src, pos, Goal::TypeDelimiter, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if type_operator::boundary(next.kind, true) {
            return missing(state, head);
        }
    }
    bang_child(src, state.mode, head)
}

fn opener(question: bool) -> (Goal, TokenKind) {
    if question {
        (Goal::TypeDelimiter, TokenKind::Question)
    } else {
        (Goal::Normal, TokenKind::Bang)
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request, nullable: bool) -> Step {
    let (goal, kind) = opener(nullable);
    let item = match scan(src, q.pos, goal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != kind {
        return failed(ParseError::Miss);
    }
    let head = Head {
        child: Request {
            pos: item.span.stop,
            ..q
        },
        start: item.span.start,
        saved: state.log.checkpoint(),
        question: nullable,
    };
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    if nullable {
        question(src, state, head)
    } else {
        bang(src, state, head)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Goal, Mode, NodeRule, ParseError, Rule};

    const QUESTION: Rule = Rule::Node(NodeRule::JsdocQuestionType);
    const BANG: Rule = Rule::Node(NodeRule::JsdocNonNullableType);

    fn request(depth: usize, probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: probe,
                ..Context::root()
            },
        }
    }

    #[test]
    fn unknown_singleton_uses_the_type_delimiter_goal() {
        for text in [" ?,", " ?}", " ?)", " ?>=", " ?=", " ?|"] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(1, false), QUESTION)
            else {
                panic!("expected an unknown JSDoc type")
            };
            assert_eq!((n.span.start, n.span.stop), (1, 2));
            assert!(matches!(s.node(n.id).unwrap().kind, Kind::JsDocUnknownType));
            assert_eq!(s.log.checkpoint(), 1);
            assert!(matches!(s.log.token(0).unwrap().goal, Goal::TypeDelimiter));
        }
    }

    #[test]
    fn only_a_probe_recovers_a_zero_width_operand() {
        for (text, rule) in [
            ("?]", QUESTION),
            ("?:", QUESTION),
            ("!&", BANG),
            ("!,", BANG),
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(1, false), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(1, true), rule)
            else {
                panic!("expected an inserted operand")
            };
            let (Kind::JsDocNullableType(id, false) | Kind::JsDocNonNullableType(id, false)) =
                s.node(n.id).unwrap().kind
            else {
                panic!("expected a prefix")
            };
            let ty = s.node(id).unwrap();
            assert!(matches!(ty.kind, Kind::MissingTypeReference));
            assert_eq!((n.span.stop, ty.span.start, ty.span.stop), (1, 1, 1));
            assert_eq!(s.log.checkpoint(), 1);
        }
    }

    #[test]
    fn bang_tries_special_references_before_primary_and_keeps_the_request() {
        for text in ["!keyof", "!readonly", "!infer", "!unique", "!new"] {
            let src = text.as_bytes();
            let mut s = Parser::empty(Mode::Ts);
            let Step::Call(Rule::Node(NodeRule::TypeReference), q, frame) =
                enter(src, &mut s, request(3, false), BANG)
            else {
                panic!("expected an initial type reference")
            };
            assert_eq!((q.pos, q.depth), (1, 2));
            let miss = Err(StageError::Parse(ParseError::Miss));
            let Step::Call(Rule::Node(NodeRule::PrimaryType), retry, frame) =
                resume(src, &mut s, frame, miss)
            else {
                panic!("expected primary retry")
            };
            assert_eq!((retry.pos, retry.depth), (1, 2));
            let pending = Err(StageError::Pending(Rule::Node(NodeRule::Type)));
            assert!(matches!(
                resume(src, &mut s, frame, pending),
                Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::Type))))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
    }

    #[test]
    fn recovering_a_name_advances_the_prefix_cursor_without_extending_its_span() {
        for (text, rule) in [("! .x", BANG), ("? .x", QUESTION)] {
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::At(n, stop)) =
                probe_incremental(text.as_bytes(), &mut s, request(64, true), rule)
            else {
                panic!("expected a prefix with a recovered child")
            };
            assert_eq!((n.span.start, n.span.stop, stop), (0, 1, text.len()));
            assert_eq!(s.log.checkpoint(), 3);
        }
    }

    #[test]
    fn question_takes_a_type_and_bang_takes_only_its_primary() {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(b"?number[]", &mut s, request(32, false), QUESTION),
            Ok(Value::Node(n)) if n.span.stop == 9
        ));
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(b"!number[]", &mut s, request(3, false), BANG),
            Ok(Value::Node(n)) if n.span.stop == 7
        ));
    }
}
