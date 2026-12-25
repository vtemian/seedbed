use super::{Frame, Reply, Step, TypeFrame, arrow_probe, failed, mapped_body};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::signed::read_readonly_modifier;
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};
use alloc::boxed::Box;

fn check(src: Input<'_, '_>, mode: Mode, pos: usize, kind: TokenKind) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t.kind == kind,
        Err(_) => false,
    }
}

fn name_in(src: Input<'_, '_>, mode: Mode, ctx: Context, pos: usize) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => arrow_probe::name(ctx, t.kind) && check(src, mode, t.span.stop, TokenKind::KwIn),
        Err(_) => false,
    }
}

fn bracket_ahead(src: Input<'_, '_>, mode: Mode, ctx: Context, pos: usize) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t.kind == TokenKind::LeftBracket && name_in(src, mode, ctx, t.span.stop),
        Err(_) => false,
    }
}

fn lead(src: Input<'_, '_>, mode: Mode, ctx: Context, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if t.kind == TokenKind::Plus || t.kind == TokenKind::Minus {
        check(src, mode, t.span.stop, TokenKind::KwReadonly)
    } else if t.kind == TokenKind::KwReadonly {
        bracket_ahead(src, mode, ctx, t.span.stop)
    } else {
        t.kind == TokenKind::LeftBracket && name_in(src, mode, ctx, t.span.stop)
    }
}

fn opening(src: Input<'_, '_>, mode: Mode, q: Request) -> Option<Token> {
    let Ok(left) = scan(src, q.pos, Goal::Normal, mode) else {
        return None;
    };
    if left.kind == TokenKind::LeftBrace && lead(src, mode, q.context, left.span.stop) {
        Some(left)
    } else {
        None
    }
}

#[derive(Clone, Copy)]
pub(super) struct Opening {
    pub(super) q: Request,
    pub(super) left: Span,
    pub(super) saved: usize,
    pub(super) readonly: Option<NodeId>,
}

fn binder(src: Input<'_, '_>, state: &mut Parser, lead: Opening, pos: usize) -> Step {
    let bracket = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if bracket.kind != TokenKind::LeftBracket {
        return failed(ParseError::SyntaxError {
            offset: bracket.span.start,
        });
    }
    let pos = bracket.span.stop;
    if let Err(e) = state.log.push(bracket) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::MappedTypeParameter),
        Request { pos, ..lead.q },
        Frame::Types(Box::new(TypeFrame::MappedKey(lead, pos))),
    )
}

fn front(src: Input<'_, '_>, state: &mut Parser, lead: Opening) -> Step {
    let q = Request {
        pos: lead.left.stop,
        ..lead.q
    };
    match read_readonly_modifier(src, state, q) {
        Ok((n, pos)) => binder(
            src,
            state,
            Opening {
                readonly: Some(n.id),
                ..lead
            },
            pos,
        ),
        Err(ParseError::Miss) => binder(src, state, lead, q.pos),
        Err(e) => failed(e),
    }
}

fn start_body(src: Input<'_, '_>, state: &mut Parser, q: Request, left: Token) -> Step {
    let lead = Opening {
        q,
        left: left.span,
        saved: state.log.checkpoint(),
        readonly: None,
    };
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    front(src, state, lead)
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    match opening(src, state.mode, q) {
        Some(left) => start_body(src, state, q, left),
        None => failed(ParseError::Miss),
    }
}

pub(super) fn after_parameter(state: &mut Parser, lead: Opening, pos: usize, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(n)) => mapped_body::remap(lead, n),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError { offset: pos }),
        Err(StageError::Pending(target)) => super::pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const MAPPED: Rule = Rule::Node(NodeRule::MappedType);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                await_context: true,
                yield_context: true,
                allow_in: false,
                ..Context::root()
            },
        }
    }

    #[test]
    fn speculative_lookahead_keeps_the_object_type_alternative() {
        let mut s = Parser::empty(Mode::Tsx);
        for text in [
            "/*",
            "{ /*",
            "{+ /*",
            "{ readonly [ /*",
            "{ [ K /*",
            "{ [ K : string ]: T }",
            "{ [ #x in T ]",
            "{ [ await in T ]",
            "{ readonly [ yield in T ]",
        ] {
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(1), MAPPED),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
        assert!(matches!(
            probe_incremental(b"{ [K in T]", &mut s, request(1), MAPPED),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }

    fn check_pending_parameter(mode: Mode) {
        for (text, count) in [
            ("p { [ K in T ]", 3),
            ("p { readonly [π in T]", 4),
            ("p { - /*π*/ readonly [ K", 5),
            ("p {+readonly [", 5),
        ] {
            let src = text.as_bytes();
            let mut s = Parser::empty(mode);
            let name = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut s, request(1), name).is_ok());
            let q = Request {
                pos: 1,
                ..request(2)
            };
            let Step::Call(target, child, frame) = enter(src, &mut s, q, MAPPED) else {
                panic!("expected a mapped binder")
            };
            assert!(matches!(target, Rule::Node(NodeRule::MappedTypeParameter)));
            assert_eq!(child.pos, text.find('[').unwrap() + 1);
            assert_eq!(child.depth, 1);
            assert!(child.context.await_context && child.context.yield_context);
            assert!(!child.context.allow_in);
            assert_eq!(s.log.checkpoint(), count);
            let reply = Err(StageError::Pending(target));
            assert!(matches!(
                resume(src, &mut s, frame, reply),
                Step::Done(Err(StageError::Pending(Rule::Node(
                    NodeRule::MappedTypeParameter
                ))))
            ));
            assert_eq!(s.log.checkpoint(), 1);
        }
    }

    #[test]
    fn pending_parameter_rewinds_the_brace_modifier_and_bracket() {
        check_pending_parameter(Mode::Ts);
        check_pending_parameter(Mode::Tsx);
    }

    #[test]
    fn missing_parameter_is_cut_at_the_cursor_after_the_bracket() {
        let src = b"{-readonly [ /* */ ]";
        let mut s = Parser::empty(Mode::Ts);
        let Step::Call(_, child, frame) = enter(src, &mut s, request(2), MAPPED) else {
            panic!("expected a mapped binder")
        };
        let miss = Err(StageError::Parse(ParseError::Miss));
        assert!(matches!(
            resume(src, &mut s, frame, miss),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError { offset })))
                if offset == child.pos && offset == 12
        ));
    }

    #[test]
    fn sign_and_readonly_commit_before_the_bracket() {
        let mut s = Parser::empty(Mode::Ts);
        let q = request(2);
        let text = "{+readonly /*π*/ ]";
        assert!(matches!(
            probe_incremental(text.as_bytes(), &mut s, q, MAPPED),
            Err(StageError::Parse(ParseError::SyntaxError { offset }))
                if offset == text.find(']').unwrap()
        ));
        assert!(matches!(
            probe_incremental(b"{-readonly /*", &mut s, q, MAPPED),
            Err(StageError::Parse(ParseError::Lexical(_)))
        ));
        let escaped = br"{+\u0072eadonly [K in T]}";
        assert!(matches!(
            probe_incremental(escaped, &mut s, q, MAPPED),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 2 }))
        ));
        let mut probe = q;
        probe.context.type_probe = true;
        probe.depth = 64;
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(escaped, &mut s, probe, MAPPED),
            Ok(Value::Node(n)) if n.span.stop == escaped.len()
        ));
        assert_eq!(s.log.checkpoint(), 9);
    }
}

#[cfg(test)]
mod tail_tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const MAPPED: Rule = Rule::Node(NodeRule::MappedType);

    fn request(type_probe: bool) -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context {
                type_probe,
                ..Context::root()
            },
        }
    }

    fn with_empty_members<'a>(s: &'a mut Parser, text: &str, probe: bool) -> &'a Kind {
        let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), s, request(probe), MAPPED)
        else {
            panic!("expected a mapped type for {text}")
        };
        assert_eq!((n.span.start, n.span.stop), (1, text.len()));
        let kind = &s.node(n.id).unwrap().kind;
        let Kind::MappedType { members, .. } = kind else {
            panic!("wrong mapped type")
        };
        let pos = text.find(" }").unwrap();
        assert_eq!((members.span.start, members.span.stop), (pos, pos));
        assert!(members.values.is_empty() && !members.trailing_comma);
        kind
    }

    #[test]
    fn mapped_member_ranges_follow_the_semicolon() {
        let text = " { [K in T]: U; readonly x: T; y? }";
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), &mut s, request(false), MAPPED)
        else {
            panic!("expected a mapped type")
        };
        let Kind::MappedType { members, .. } = &s.node(n.id).unwrap().kind else {
            panic!("expected two members")
        };
        assert_eq!(members.span.start, text.find(';').unwrap() + 1);
        assert_eq!(members.span.stop, text.find(" }").unwrap());
        assert_eq!(members.values.len(), 2);
        assert_eq!(n.span.stop, text.len());
    }

    #[test]
    fn signs_and_the_semicolon_own_distinct_boundaries() {
        let mut s = Parser::empty(Mode::Ts);
        let text = " { -readonly [K in keyof T as U]+?: V; }";
        let Kind::MappedType {
            readonly: Some(ro),
            parameter,
            name: Some(name),
            question: Some(marker),
            ty: Some(ty),
            ref members,
        } = *with_empty_members(&mut s, text, false)
        else {
            panic!("missing mapped fields")
        };
        let end = members.span.stop;
        for (id, part) in [
            (ro, "-"),
            (parameter, "K in keyof T"),
            (name, "U"),
            (marker, "+"),
            (ty, "V"),
        ] {
            let span = s.node(id).unwrap().span;
            assert_eq!(&text[span.start..span.stop], part);
        }
        assert_eq!(end, text.find(';').unwrap() + 1);
    }

    #[test]
    fn missing_type_names_preserve_both_cursor_and_span() {
        let mut s = Parser::empty(Mode::Tsx);
        let text = " { [K in .X as .Y]?: .Z }";
        let Kind::MappedType {
            parameter,
            name: Some(name),
            ty: Some(ty),
            ..
        } = *with_empty_members(&mut s, text, true)
        else {
            panic!("expected the recovered fields")
        };
        assert_eq!(
            s.node(parameter).unwrap().span.stop,
            text.find(" as").unwrap()
        );
        for (id, tail) in [(name, " .Y"), (ty, " .Z")] {
            let at = text.find(tail).unwrap();
            let span = s.node(id).unwrap().span;
            assert_eq!((span.start, span.stop), (at, at));
        }
    }

    #[test]
    fn committed_errors_precede_the_member_request() {
        for (text, marker) in [
            ("{ [K in T as U : X }", ':'),
            ("{ [K in T] + x }", 'x'),
            ("{ [K in T]: U x }", 'x'),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(false), MAPPED),
                Err(StageError::Parse(ParseError::SyntaxError { offset }))
                    if offset == text.find(marker).unwrap()
            ));
        }
    }

    #[test]
    fn pending_members_rewind_through_the_annotation_and_constraint() {
        let src = b"p {+readonly [K in T as U]-?: V; x: string; get y(){class C{}}}";
        let mut s = Parser::empty(Mode::Tsx);
        let mut q = request(false);
        let id = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut s, q, id).is_ok());
        q.pos = 1;
        assert!(matches!(
            suspend_declaration(src, &mut s, q, MAPPED),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(s.log.checkpoint(), 1);
        assert!(s.log.token(1).is_none());
    }
}
