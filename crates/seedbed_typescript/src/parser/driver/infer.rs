use super::{
    Frame, Reply, Step, TypeFrame, annotation, arrow_probe, cursor, failed, pending, publish,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Head {
    q: Request,
    saved: usize,
    start: usize,
    ident: Parsed,
    mark: usize,
}

pub(super) enum Phase {
    Review(Token),
    Constraint(usize),
}

fn emit(state: &mut Parser, head: Head, constraint: Option<NodeId>, stop: usize) -> Step {
    let parameter = Node {
        span: Span {
            start: head.ident.span.start,
            stop,
        },
        context: head.q.context,
        kind: Kind::TypeParameter {
            modifiers: None,
            name: head.ident.id,
            constraint,
            default_type: None,
            expression: None,
        },
    };
    let param = match publish(state, parameter) {
        Step::Done(Ok(Value::Node(n))) => n,
        other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => return other,
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop,
            },
            context: head.q.context,
            kind: Kind::InferType(param.id),
        },
    )
}

fn bare(state: &mut Parser, head: Head) -> Step {
    let stop = head.ident.span.stop;
    emit(state, head, None, stop)
}

fn outer_question(ctx: Context, kind: TokenKind) -> bool {
    ctx.allow_conditional_type && kind == TokenKind::Question
}

fn finish(src: Input<'_, '_>, state: &mut Parser, head: Head, value: cursor::Read) -> Step {
    let next = match scan(src, value.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if outer_question(head.q.context, next.kind) {
        state.log.rewind(head.mark);
        return bare(state, head);
    }
    emit(state, head, Some(value.node.id), value.stop)
}

fn operand(q: Request) -> Request {
    Request {
        context: Context {
            yield_context: false,
            await_context: false,
            allow_conditional_type: false,
            ..q.context
        },
        ..q
    }
}

fn target(src: Input<'_, '_>, state: &mut Parser, head: Head, pos: usize) -> Step {
    let q = Request { pos, ..head.q };
    if q.context.type_probe {
        let t = match scan(src, pos, Goal::TypeDelimiter, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if annotation::boundary(t.kind) {
            return match annotation::missing(state, q) {
                Step::Done(Ok(Value::Node(n))) => finish(
                    src,
                    state,
                    head,
                    cursor::Read {
                        node: n,
                        stop: n.span.stop,
                    },
                ),
                other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
            };
        }
    }
    Step::Call(
        Rule::Node(NodeRule::Type),
        operand(q),
        Frame::Types(Box::new(TypeFrame::Infer(head, Phase::Constraint(pos)))),
    )
}

fn bound(src: Input<'_, '_>, state: &mut Parser, head: Head, kw: Token) -> Step {
    if invalid_escape(head.q.context, kw.flags) {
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

fn question(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t.kind == TokenKind::Question,
        Err(_) => false,
    }
}

fn reviewed(src: Input<'_, '_>, state: &mut Parser, head: Head, kw: Token, discard: bool) -> Step {
    state.log.rewind(head.mark);
    if discard {
        bare(state, head)
    } else {
        bound(src, state, head, kw)
    }
}

fn review(src: Input<'_, '_>, state: &mut Parser, head: Head, kw: Token) -> Step {
    let pos = kw.span.stop;
    let Ok(t) = scan(src, pos, Goal::TypeDelimiter, state.mode) else {
        return bound(src, state, head, kw);
    };
    if annotation::boundary(t.kind) {
        let discard = question(src, state.mode, pos);
        return reviewed(src, state, head, kw, discard);
    }
    let context = Context {
        type_probe: true,
        ..head.q.context
    };
    let q = Request {
        pos,
        context,
        ..head.q
    };
    Step::Call(
        Rule::Node(NodeRule::Type),
        operand(q),
        Frame::Types(Box::new(TypeFrame::Infer(head, Phase::Review(kw)))),
    )
}

fn needs_review(ctx: Context, kw: &Token) -> bool {
    !ctx.type_probe && ctx.allow_conditional_type && kw.preceding_line_break()
}

fn constraint(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let kw = match scan(src, head.ident.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if kw.kind != TokenKind::KwExtends {
        return bare(state, head);
    }
    if needs_review(head.q.context, &kw) {
        review(src, state, head, kw)
    } else {
        bound(src, state, head, kw)
    }
}

fn allowed(ctx: Context, kind: TokenKind, named: bool) -> bool {
    ctx.type_probe || kind == TokenKind::Eof || named
}

fn recover(state: &mut Parser, q: Request, t: Token) -> Result<Parsed, ParseError> {
    if !q.context.type_probe {
        return Err(ParseError::SyntaxError { offset: q.pos });
    }
    if t.kind == TokenKind::PrivateIdentifier {
        return record(state, q.context, t, Kind::PrivateIdentifier);
    }
    state.push(Node {
        span: Span {
            start: q.pos,
            stop: q.pos,
        },
        context: q.context,
        kind: Kind::Identifier,
    })
}

fn read_name(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Result<Parsed, ParseError> {
    let t = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let named = arrow_probe::name(q.context, t.kind);
    if !allowed(q.context, t.kind, named) {
        return Err(ParseError::SyntaxError {
            offset: t.span.start,
        });
    }
    if q.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    if named {
        return record(state, q.context, t, Kind::Identifier);
    }
    recover(state, q, t)
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let kw = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if kw.kind != TokenKind::KwInfer {
        return failed(ParseError::Miss);
    }
    let start = kw.span.start;
    if invalid_escape(q.context, kw.flags) {
        return failed(ParseError::SyntaxError { offset: start });
    }
    let saved = state.log.checkpoint();
    let pos = kw.span.stop;
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    let ident = match read_name(src, state, Request { pos, ..q }) {
        Ok(n) => n,
        Err(e) => return failed(e),
    };
    let head = Head {
        q,
        saved,
        start,
        ident,
        mark: state.log.checkpoint(),
    };
    constraint(src, state, head)
}

pub(super) fn resume(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    phase: Phase,
    reply: Reply,
) -> Step {
    match phase {
        Phase::Review(kw) => match reply {
            Ok(x) => match cursor::unpack(&x) {
                Some(n) => {
                    let discard = question(src, state.mode, n.stop);
                    reviewed(src, state, head, kw, discard)
                }
                None => Step::Done(Ok(x)),
            },
            Err(StageError::Parse(
                ParseError::Miss | ParseError::Lexical(_) | ParseError::SyntaxError { .. },
            )) => reviewed(src, state, head, kw, false),
            Err(StageError::Pending(target)) => pending(state, head.saved, target),
            other => Step::Done(other),
        },
        Phase::Constraint(pos) => match reply {
            Ok(x) => match cursor::unpack(&x) {
                Some(n) => finish(src, state, head, n),
                None => Step::Done(Ok(x)),
            },
            Err(StageError::Pending(target)) => pending(state, head.saved, target),
            Err(StageError::Parse(ParseError::Miss)) => {
                failed(ParseError::SyntaxError { offset: pos })
            }
            other => Step::Done(other),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        Reply, Step, enter_plain as enter, probe_incremental, resume_plain as resume,
    };
    use crate::full::{Context, Kind, Parsed, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule, TokenKind};

    const INFER: Rule = Rule::Node(NodeRule::InferType);
    const QUERY: Rule = Rule::Node(NodeRule::TypeQuery);
    const KEYWORD: Rule = Rule::Node(NodeRule::KeywordType);

    fn request(probe: bool) -> Request {
        Request {
            pos: 0,
            depth: 2,
            context: Context {
                type_probe: probe,
                ..Context::root()
            },
        }
    }

    fn result(reply: &Reply) -> Parsed {
        let Ok(Value::Node(n)) = reply else {
            panic!("expected an infer type")
        };
        *n
    }

    fn parameter(state: &Parser, n: Parsed) -> &Kind {
        let Kind::InferType(id) = state.node(n.id).unwrap().kind else {
            panic!("expected an infer type")
        };
        let param = state.node(id).unwrap();
        assert_eq!(param.span.stop, n.span.stop);
        &param.kind
    }

    fn recover_name(mode: Mode, text: &str, offset: usize) {
        let mut s = Parser::empty(mode);
        let r = probe_incremental(text.as_bytes(), &mut s, request(false), INFER);
        assert!(matches!(
            r,
            Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
        ));
        let mut s = Parser::empty(mode);
        let n = result(&probe_incremental(
            text.as_bytes(),
            &mut s,
            request(true),
            INFER,
        ));
        let Kind::TypeParameter { name, .. } = *parameter(&s, n) else {
            panic!("expected a type parameter")
        };
        let child = s.node(name).unwrap();
        if text.contains('#') {
            assert!(matches!(child.kind, Kind::PrivateIdentifier));
        } else {
            assert!(matches!(child.kind, Kind::Identifier));
        }
        let stop = if text.contains(',') { 5 } else { text.len() };
        assert_eq!(
            (n.span.start, n.span.stop, child.span.stop),
            (0, stop, stop)
        );
    }

    #[test]
    fn missing_private_and_escaped_names_require_a_probe() {
        for mode in [Mode::Ts, Mode::Tsx] {
            recover_name(mode, "infer", 5);
            recover_name(mode, "infer  #p", 7);
            recover_name(mode, "infer  ,", 7);
            recover_name(mode, r"\u0069nfer U", 0);
        }
    }

    #[test]
    fn name_validation_precedes_depth_and_empty_constraints_recover_in_the_outer_context() {
        let mut s = Parser::empty(Mode::Ts);
        let mut q = request(false);
        q.depth = 1;
        assert!(matches!(
            probe_incremental(b"infer ,", &mut s, q, INFER),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 6 }))
        ));
        assert!(matches!(
            probe_incremental(b"infer", &mut s, q, INFER),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let mut s = Parser::empty(Mode::Ts);
        let n = result(&probe_incremental(
            b"infer T extends ,",
            &mut s,
            request(true),
            INFER,
        ));
        let Kind::TypeParameter {
            constraint: Some(id),
            ..
        } = *parameter(&s, n)
        else {
            panic!("expected a recovered constraint")
        };
        let missing = s.node(id).unwrap();
        assert!(matches!(missing.kind, Kind::MissingTypeReference));
        assert!(missing.context.allow_conditional_type && missing.context.type_probe);
        assert_eq!((missing.span.start, missing.span.stop), (15, 15));
        assert_eq!(s.log.checkpoint(), 3);
    }

    fn keyword_child(text: &str, allow: bool, calls: &[bool], retained: bool) {
        let bytes = text.as_bytes();
        let mut s = Parser::empty(Mode::Tsx);
        let mut q = request(false);
        q.context.allow_conditional_type = allow;
        q.context.await_context = true;
        q.context.yield_context = true;
        let mut step = enter(bytes, &mut s, q, INFER);
        for &trial in calls {
            let Step::Call(Rule::Node(NodeRule::Type), child, frame) = step else {
                panic!("expected a type request")
            };
            assert_eq!(child.depth, 1);
            assert!(!child.context.allow_conditional_type);
            assert!(!child.context.yield_context && !child.context.await_context);
            assert_eq!(child.context.type_probe, trial);
            let r = probe_incremental(bytes, &mut s, child, KEYWORD);
            step = resume(bytes, &mut s, frame, r);
        }
        let Step::Done(r) = step else {
            panic!("unexpected type request")
        };
        let n = result(&r);
        let Kind::TypeParameter { constraint, .. } = parameter(&s, n) else {
            panic!("expected a type parameter")
        };
        assert_eq!(constraint.is_some(), retained);
        assert_eq!(
            n.span.stop,
            if retained {
                text.find("number").unwrap() + 6
            } else {
                7
            }
        );
        assert_eq!(s.log.checkpoint(), if retained { 4 } else { 2 });
        assert!(matches!(
            s.log.token(1).unwrap().kind,
            TokenKind::Identifier
        ));
    }

    #[test]
    fn conditional_questions_discard_both_ordinary_and_speculative_constraints() {
        keyword_child("infer T extends number ?", true, &[false], false);
        keyword_child("infer T extends number ?", false, &[false], true);
        keyword_child("infer T\nextends number ?", true, &[true], false);
        keyword_child("infer T\nextends number", true, &[true, false], true);
        keyword_child("infer T\nextends number ?", false, &[false], true);
    }

    #[test]
    fn pending_restores_the_original_prefix_and_a_committed_miss_cuts_after_extends() {
        for src in [b"p infer T extends A".as_slice(), b"p infer T\nextends A"] {
            let mut s = Parser::empty(Mode::Ts);
            let q = request(false);
            let id = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut s, q, id).is_ok());
            let Step::Call(_, _, frame) = enter(src, &mut s, Request { pos: 1, ..q }, INFER) else {
                panic!("expected a type request")
            };
            let next = resume(src, &mut s, frame, Err(StageError::Pending(QUERY)));
            assert!(matches!(next, Step::Done(Err(StageError::Pending(_)))));
            assert_eq!(s.log.checkpoint(), 1);
        }
        let bytes = b"infer T\nextends A";
        let mut s = Parser::empty(Mode::Ts);
        let Step::Call(_, _, trial) = enter(bytes, &mut s, request(false), INFER) else {
            panic!("expected speculative type")
        };
        let miss = Err(StageError::Parse(ParseError::Miss));
        let Step::Call(_, _, bound) = resume(
            bytes,
            &mut s,
            trial,
            Err(StageError::Parse(ParseError::Miss)),
        ) else {
            panic!("expected committed type")
        };
        assert!(matches!(
            resume(bytes, &mut s, bound, miss),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 15
            })))
        ));
    }
}
