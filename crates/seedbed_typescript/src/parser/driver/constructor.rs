use super::{Frame, Step, failed};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::full::{Context, Parser, Request};
use crate::parser::primary::permits_reference;
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::token::{Goal, TokenKind};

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

pub(super) fn start(src: &[u8], state: &Parser, inner: Request) -> Step {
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
    Step::Call(
        Rule::Node(NodeRule::MemberExpression),
        Request { pos, ..inner },
        Frame::Forward,
    )
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter, probe_incremental};
    use crate::full::{Context, Parser, Request, StageError};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule};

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
    fn members_start_before_trivia_and_keep_the_original_prefix() {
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
            assert!(matches!(
                probe_incremental(src, &mut state, request(1), NEW),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert!(matches!(
                probe_incremental(src, &mut state, request(2), NEW),
                Err(StageError::Pending(Rule::Node(NodeRule::MemberExpression)))
            ));
            assert_eq!(state.log.checkpoint(), 0);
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
