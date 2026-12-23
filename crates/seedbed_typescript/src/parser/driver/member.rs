use super::{Frame, Step, failed};
use crate::error::ParseError;
use crate::parser::full::Request;
use crate::parser::rule::{AccessRule, Rule};
use crate::scanner::scan;
use crate::token::{Goal, Mode, TokenKind};

pub(super) fn optional(src: &[u8], mode: Mode, inner: Request) -> Step {
    let question = match scan(src, inner.pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if question.kind != TokenKind::QuestionDot {
        return failed(ParseError::Miss);
    }
    Step::Call(
        Rule::Access(AccessRule::OptionalSuffix),
        Request {
            pos: question.span.stop,
            ..inner
        },
        Frame::Forward,
    )
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter, probe_incremental};
    use crate::full::{Context, JsxEntry, Parser, Request, StageError};
    use crate::{AccessRule, ChainRule, LexError, Mode, ParseError, Rule};

    const CHAIN: Rule = Rule::Chain(ChainRule::OptionalChain);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                yield_context: true,
                allow_in: false,
                jsx_entry: JsxEntry::Attribute,
                ..Context::root()
            },
        }
    }

    #[test]
    fn optional_chain_peeks_before_requesting_the_first_suffix() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(0), CHAIN),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(1), CHAIN),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 2 }
            )))
        ));
        for text in ["", "?", ".", "?.3"] {
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut state, request(1), CHAIN),
                Err(StageError::Parse(ParseError::Miss))
            ));
        }
        assert!(matches!(
            probe_incremental(b"?.", &mut state, request(1), CHAIN),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let src = b" ?. /*";
        let target = Rule::Access(AccessRule::OptionalSuffix);
        let Step::Call(Rule::Access(AccessRule::OptionalSuffix), child, _) =
            enter(src, &mut state, request(2), CHAIN)
        else {
            panic!("expected an optional suffix request")
        };
        assert_eq!((child.pos, child.depth), (3, 1));
        assert!(child.context.yield_context && !child.context.allow_in);
        for rule in [CHAIN, target] {
            assert!(matches!(
                probe_incremental(src, &mut state, request(2), rule),
                Err(StageError::Pending(Rule::Access(
                    AccessRule::OptionalSuffix
                )))
            ));
        }
        assert_eq!(state.log.checkpoint(), 0);
    }
}
