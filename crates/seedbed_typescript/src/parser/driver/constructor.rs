use super::{Frame, Reply, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::primary::permits_reference;
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Head {
    saved: usize,
    inner: Request,
    keyword: Span,
}

fn lead(context: Context, kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Eof
            | TokenKind::KwThis
            | TokenKind::KwSuper
            | TokenKind::KwNull
            | TokenKind::KwTrue
            | TokenKind::KwFalse
            | TokenKind::NumericLiteral
            | TokenKind::BigIntLiteral
            | TokenKind::StringLiteral
            | TokenKind::TemplateHead
            | TokenKind::NoSubstitutionTemplateLiteral
            | TokenKind::PrivateIdentifier
            | TokenKind::LeftParen
            | TokenKind::LeftBracket
            | TokenKind::LeftBrace
            | TokenKind::KwFunction
            | TokenKind::KwClass
            | TokenKind::KwNew
            | TokenKind::At
            | TokenKind::Slash
            | TokenKind::SlashAssign
    ) || (NameRole::Ordinary.accepts(kind) && permits_reference(context, kind))
}

pub(super) fn start(src: &[u8], state: &mut Parser, inner: Request) -> Step {
    let kw = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if kw.kind != TokenKind::KwNew {
        return failed(ParseError::Miss);
    }
    let pos = kw.span.stop;
    let next = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::Dot {
        return failed(ParseError::Miss);
    }
    if !lead(inner.context, next.kind) {
        return failed(ParseError::SyntaxError {
            offset: next.span.start,
        });
    }
    let head = Head {
        saved: state.log.checkpoint(),
        inner,
        keyword: kw.span,
    };
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::MemberExpression),
        Request { pos, ..inner },
        Frame::ConstructorMember(head),
    )
}

pub(super) fn after_member(src: &[u8], state: &mut Parser, head: Head, reply: Reply) -> Step {
    let ctor = match reply {
        Ok(Value::Node(ctor)) => ctor,
        Err(StageError::Parse(ParseError::Miss)) => {
            return failed(ParseError::SyntaxError {
                offset: head.keyword.stop,
            });
        }
        Err(StageError::Pending(target)) => return pending(state, head.saved, target),
        other => return Step::Done(other),
    };
    let next = match scan(src, ctor.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::QuestionDot {
        return failed(ParseError::SyntaxError {
            offset: next.span.start,
        });
    }
    Step::Call(
        Rule::Delimited(DelimitedRule::Arguments),
        Request {
            pos: ctor.span.stop,
            ..head.inner
        },
        Frame::ConstructorArguments(head, ctor),
    )
}

pub(super) fn after_arguments(state: &mut Parser, head: Head, ctor: Parsed, reply: Reply) -> Step {
    let (stop, args) = match reply {
        Ok(Value::Delimited(span, args)) => (span.stop, Some(args)),
        Err(StageError::Parse(ParseError::Miss)) => (ctor.span.stop, None),
        Err(StageError::Pending(target)) => return pending(state, head.saved, target),
        other => return Step::Done(other),
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.keyword.start,
                stop,
            },
            context: head.inner.context,
            kind: Kind::NewExpression(ctor.id, args),
        },
    )
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter, probe_incremental};
    use crate::full::{Context, Parser, Request, StageError};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const NEW: Rule = Rule::Node(NodeRule::NewExpression);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn constructor_lookahead_precedes_member_depth() {
        let mut state = Parser::empty(Mode::Ts);
        for src in ["x", "newer", "new /*x*/ .target"] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(1), NEW),
                Err(StageError::Parse(ParseError::Miss))
            ));
        }
        for (src, at) in [("new ;", 4), ("new /*π*/ +x", 11), ("new?.X", 3)] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(1), NEW),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == at
            ));
        }
        assert!(matches!(
            probe_incremental(b"new /*", &mut state, request(1), NEW),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 6 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn members_start_before_trivia_and_only_after_committing_new() {
        for input in [
            "new",
            "new /*x*/ X",
            "new class {}",
            "new #x",
            "new /=a/",
            "new (C)",
        ] {
            let src = input.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            let Step::Call(Rule::Node(NodeRule::MemberExpression), child, _) =
                enter(src, &mut state, request(2), NEW)
            else {
                panic!("expected a constructor member")
            };
            assert_eq!((child.pos, child.depth), (3, 1));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(matches!(state.log.token(0).unwrap().kind, TokenKind::KwNew));
            let mut short = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src, &mut short, request(1), NEW),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut pending = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src, &mut pending, request(2), NEW),
                Err(StageError::Pending(Rule::Node(NodeRule::MemberExpression)))
            ));
            assert_eq!(pending.log.checkpoint(), 0);
        }
    }

    #[test]
    fn constructor_names_respect_generator_and_async_contexts() {
        for (src, generator) in [("new yield", true), ("new await", false)] {
            let mut state = Parser::empty(Mode::Ts);
            let mut q = request(2);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, q, NEW),
                Err(StageError::Pending(Rule::Node(NodeRule::MemberExpression)))
            ));
            let mut state = Parser::empty(Mode::Ts);
            q.context.yield_context = generator;
            q.context.await_context = !generator;
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, q, NEW),
                Err(StageError::Parse(ParseError::SyntaxError { offset: 4 }))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
    }
}
