use super::{Frame, Step, arrow_probe, failed};
use crate::error::ParseError;
use crate::parser::full::{Context, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::signed::parse_readonly_modifier;
use crate::scanner::scan;
use crate::token::{Goal, Mode, Token, TokenKind};

fn check(src: &[u8], mode: Mode, pos: usize, kind: TokenKind) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t.kind == kind,
        Err(_) => false,
    }
}

fn name_in(src: &[u8], mode: Mode, ctx: Context, pos: usize) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => arrow_probe::name(ctx, t.kind) && check(src, mode, t.span.stop, TokenKind::KwIn),
        Err(_) => false,
    }
}

fn bracket_ahead(src: &[u8], mode: Mode, ctx: Context, pos: usize) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t.kind == TokenKind::LeftBracket && name_in(src, mode, ctx, t.span.stop),
        Err(_) => false,
    }
}

fn lead(src: &[u8], mode: Mode, ctx: Context, pos: usize) -> bool {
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

fn opening(src: &[u8], mode: Mode, q: Request) -> Option<Token> {
    let Ok(left) = scan(src, q.pos, Goal::Normal, mode) else {
        return None;
    };
    if left.kind == TokenKind::LeftBrace && lead(src, mode, q.context, left.span.stop) {
        Some(left)
    } else {
        None
    }
}

fn binder(src: &[u8], state: &mut Parser, q: Request, saved: usize) -> Step {
    let bracket = match scan(src, q.pos, Goal::Normal, state.mode) {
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
        Request { pos, ..q },
        Frame::Cut(saved, pos),
    )
}

fn front(src: &[u8], state: &mut Parser, q: Request, saved: usize) -> Step {
    match parse_readonly_modifier(src, state, q) {
        Ok((_, pos)) => binder(src, state, Request { pos, ..q }, saved),
        Err(ParseError::Miss) => binder(src, state, q, saved),
        Err(e) => failed(e),
    }
}

fn start_body(src: &[u8], state: &mut Parser, q: Request, left: Token) -> Step {
    let saved = state.log.checkpoint();
    let pos = left.span.stop;
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    front(src, state, Request { pos, ..q }, saved)
}

pub(super) fn start(src: &[u8], state: &mut Parser, q: Request) -> Step {
    match opening(src, state.mode, q) {
        Some(left) => start_body(src, state, q, left),
        None => failed(ParseError::Miss),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter, probe_incremental, resume};
    use crate::full::{Context, Parser, Request, StageError};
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

    #[test]
    fn pending_parameter_rewinds_the_brace_modifier_and_bracket() {
        for mode in [Mode::Ts, Mode::Tsx] {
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
                let reply = probe_incremental(src, &mut s, child, target);
                assert!(matches!(
                    resume(src, &mut s, frame, reply),
                    Step::Done(Err(StageError::Pending(Rule::Node(
                        NodeRule::MappedTypeParameter
                    ))))
                ));
                assert_eq!(s.log.checkpoint(), 1);
            }
        }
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
        let before = s.log.checkpoint();
        assert!(matches!(
            probe_incremental(escaped, &mut s, probe, MAPPED),
            Err(StageError::Pending(Rule::Node(
                NodeRule::MappedTypeParameter
            )))
        ));
        assert_eq!(s.log.checkpoint(), before);
    }
}
