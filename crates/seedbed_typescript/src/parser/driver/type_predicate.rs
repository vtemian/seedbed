use super::arrow_probe::name;
use super::{Frame, Reply, Step, TypeFrame, annotation, cursor, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::named::property_word;
use crate::parser::primary::read_identifier_reference;
use crate::parser::primary::read_private_name;
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::parser::type_word::read_this_type;
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
struct Seed {
    saved: usize,
    q: Request,
    modifier: Option<Parsed>,
}

#[derive(Clone, Copy)]
pub(super) struct Head {
    seed: Seed,
    subject: Parsed,
}

fn ahead(src: Input<'_, '_>, mode: Mode, pos: usize) -> Option<Token> {
    let Ok(kw) = scan(src, pos, Goal::Normal, mode) else {
        return None;
    };
    if kw.kind != TokenKind::KwAsserts {
        return None;
    }
    let Ok(next) = scan(src, kw.span.stop, Goal::Normal, mode) else {
        return None;
    };
    if !next.preceding_line_break() && property_word(next.kind) {
        Some(kw)
    } else {
        None
    }
}

fn allowed(context: Context, kind: TokenKind) -> bool {
    name(context, kind) || (context.type_probe && kind == TokenKind::PrivateIdentifier)
}

fn assertion_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
) -> Result<Parsed, ParseError> {
    let item = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !allowed(q.context, item.kind) {
        return Err(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    match read_identifier_reference(src, state, q) {
        Err(ParseError::Miss) => read_private_name(src, state, q),
        other => other,
    }
}

fn subject(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    assertion: bool,
) -> Result<Parsed, ParseError> {
    match read_this_type(src, state, q) {
        Err(ParseError::Miss) => {
            if assertion {
                assertion_name(src, state, q)
            } else {
                read_identifier_reference(src, state, q)
            }
        }
        other => other,
    }
}

fn miss(state: &mut Parser, saved: usize) -> Step {
    state.log.rewind(saved);
    failed(ParseError::Miss)
}

fn finish(state: &mut Parser, head: Head, ty: Option<Parsed>) -> Step {
    let (modifier, start) = match head.seed.modifier {
        Some(kw) => (Some(kw.id), kw.span.start),
        None => (None, head.subject.span.start),
    };
    let (ty, stop) = match ty {
        Some(n) => (Some(n.id), n.span.stop),
        None => (None, head.subject.span.stop),
    };
    publish(
        state,
        Node {
            span: Span { start, stop },
            context: head.seed.q.context,
            kind: Kind::TypePredicate {
                modifier,
                subject: head.subject.id,
                ty,
            },
        },
    )
}

pub(super) fn after_type(state: &mut Parser, head: Head, pos: usize, reply: Reply) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => cursor::carry(finish(state, head, Some(item.node)), item.stop),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError { offset: pos }),
        Err(StageError::Pending(target)) => pending(state, head.seed.saved, target),
        other => Step::Done(other),
    }
}

fn target(src: Input<'_, '_>, state: &mut Parser, head: Head, pos: usize) -> Step {
    let q = Request { pos, ..head.seed.q };
    if q.context.type_probe {
        let next = match scan(src, pos, Goal::TypeDelimiter, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if annotation::boundary(next.kind) {
            return match annotation::missing(state, q) {
                Step::Done(Ok(Value::Node(n))) => finish(state, head, Some(n)),
                other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
            };
        }
    }
    Step::Call(
        Rule::Node(NodeRule::Type),
        q,
        Frame::Types(Box::new(TypeFrame::Predicate(head, pos))),
    )
}

fn follows(assertion: bool, kw: &Token) -> bool {
    kw.kind == TokenKind::KwIs && (assertion || !kw.preceding_line_break())
}

fn tail(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let kw = match scan(src, head.subject.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let assertion = head.seed.modifier.is_some();
    if !follows(assertion, &kw) {
        return if assertion {
            finish(state, head, None)
        } else {
            miss(state, head.seed.saved)
        };
    }
    if invalid_escape(head.seed.q.context, kw.flags) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let pos = kw.span.stop;
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    target(src, state, head, pos)
}

fn read(src: Input<'_, '_>, state: &mut Parser, seed: Seed, pos: usize) -> Step {
    let q = Request { pos, ..seed.q };
    match subject(src, state, q, seed.modifier.is_some()) {
        Err(ParseError::Miss) => miss(state, seed.saved),
        Err(e) => failed(e),
        Ok(subject) => tail(src, state, Head { seed, subject }),
    }
}

pub(super) fn simple(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let seed = Seed {
        saved: state.log.checkpoint(),
        q,
        modifier: None,
    };
    read(src, state, seed, q.pos)
}

pub(super) fn assertion(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let Some(kw) = ahead(src, state.mode, q.pos) else {
        return failed(ParseError::Miss);
    };
    if invalid_escape(q.context, kw.flags) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let saved = state.log.checkpoint();
    let pos = kw.span.stop;
    let modifier = match record(state, q.context, kw, Kind::AssertsKeyword) {
        Ok(t) => Some(t),
        Err(e) => return failed(e),
    };
    read(src, state, Seed { saved, q, modifier }, pos)
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const SIMPLE: Rule = Rule::Node(NodeRule::TypePredicate);
    const ASSERT: Rule = Rule::Node(NodeRule::AssertsPredicate);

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

    fn predicate_fields(mode: Mode) {
        for (text, rule, modifier, this, typed) in [
            (" π is number", SIMPLE, false, false, true),
            (" this is string", SIMPLE, false, true, true),
            (" asserts x", ASSERT, true, false, false),
            (" asserts this", ASSERT, true, true, false),
            (" asserts /*x*/ π\nis false", ASSERT, true, false, true),
            (" asserts this is number", ASSERT, true, true, true),
        ] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(64, false), rule)
            else {
                panic!("expected a predicate in {text}")
            };
            assert_eq!((n.span.start, n.span.stop), (1, text.len()));
            let node = s.node(n.id).unwrap();
            assert!(!node.context.allow_conditional_type);
            let Kind::TypePredicate {
                modifier: kw,
                subject,
                ty,
            } = node.kind
            else {
                panic!("invalid node")
            };
            assert_eq!((kw.is_some(), ty.is_some()), (modifier, typed));
            if let Some(id) = kw {
                assert!(matches!(s.node(id).unwrap().kind, Kind::AssertsKeyword));
            }
            assert_eq!(
                matches!(s.node(subject).unwrap().kind, Kind::ThisType),
                this
            );
            assert_eq!(
                s.log.checkpoint(),
                1 + usize::from(modifier) + 2 * usize::from(typed)
            );
        }
    }

    #[test]
    fn predicate_fields_and_line_terminators_preserve_the_owner_context() {
        predicate_fields(Mode::Ts);
        predicate_fields(Mode::Tsx);
    }

    #[test]
    fn misses_do_not_consume_a_subject_or_commit_lookahead_errors() {
        for (text, rule) in [
            ("p this", SIMPLE),
            ("p x\nis T", SIMPLE),
            ("p x /*\n*/ is number", SIMPLE),
            ("p asserts\nx", ASSERT),
            ("p asserts /*", ASSERT),
            ("p /*", ASSERT),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request(2, false);
            let name = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(text.as_bytes(), &mut s, q, name).is_ok());
            q.pos = 1;
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, q, rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 1);
            assert_eq!(s.log.token(0).unwrap().span.stop, 1);
        }
    }

    #[test]
    fn private_subjects_and_escaped_type_keywords_require_a_probe() {
        for (text, rule, offset) in [
            ("asserts #x", ASSERT, 8),
            (r"ass\u0065rts x", ASSERT, 0),
            (r"this \u0069s number", SIMPLE, 5),
            (r"asserts x i\u{73} number", ASSERT, 10),
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let src = text.as_bytes();
            assert!(matches!(
                probe_incremental(src, &mut s, request(64, false), rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset: got })) if got == offset
            ));
            let mut s = Parser::empty(Mode::Tsx);
            assert!(probe_incremental(src, &mut s, request(64, true), rule).is_ok());
        }
    }

    #[test]
    fn the_subject_spends_depth_but_probe_holes_do_not() {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"x is ,", &mut s, request(1, true), SIMPLE),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let Ok(Value::Node(p)) = probe_incremental(b"x is ,", &mut s, request(2, true), SIMPLE)
        else {
            panic!("expected a missing type")
        };
        let Kind::TypePredicate { ty: Some(ty), .. } = s.node(p.id).unwrap().kind else {
            panic!("missing target")
        };
        assert_eq!((p.span.stop, s.log.checkpoint()), (4, 2));
        let ty = s.node(ty).unwrap();
        assert_eq!((ty.span.start, ty.span.stop), (4, 4));
        assert!(matches!(ty.kind, Kind::MissingTypeReference));
    }

    #[test]
    fn target_miss_and_pending_are_distinct_after_is() {
        for pending in [false, true] {
            let mut s = Parser::empty(Mode::Ts);
            let src = b"p asserts x is T";
            let mut q = request(3, false);
            let name = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut s, q, name).is_ok());
            q.pos = 1;
            let Step::Call(Rule::Node(NodeRule::Type), target, frame) =
                enter(src, &mut s, q, ASSERT)
            else {
                panic!("expected the type request")
            };
            assert_eq!((target.pos, target.depth, s.log.checkpoint()), (14, 2, 4));
            assert!(!target.context.allow_conditional_type);
            if pending {
                let reply = Err(StageError::Pending(Rule::Node(NodeRule::TypeQuery)));
                assert!(matches!(
                    resume(src, &mut s, frame, reply),
                    Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::TypeQuery))))
                ));
                assert_eq!(s.log.checkpoint(), 1);
                assert!(s.log.token(1).is_none());
            } else {
                let miss = Err(StageError::Parse(ParseError::Miss));
                assert!(matches!(
                    resume(src, &mut s, frame, miss),
                    Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                        offset: 14
                    })))
                ));
            }
        }
    }
}
