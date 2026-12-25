use super::arrow_probe::{Decision, decide};
use super::{Frame, Step, failed};
use crate::error::ParseError;
use crate::parser::full::Request;
use crate::parser::reader::Input;
use crate::parser::rule::{DelimitedRule, Rule};
use crate::token::Mode;

pub(super) fn start(src: Input<'_, '_>, mode: Mode, inner: Request) -> Step {
    match decide(src, mode, inner, false, true) {
        Err(e) => failed(e),
        Ok(Decision::Declined) => failed(ParseError::Miss),
        Ok(Decision::Possible | Decision::Definite) => Step::Call(
            Rule::Delimited(DelimitedRule::TypeParameters),
            inner,
            Frame::Forward,
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, Goal, LexError, Mode, ParseError, Rule, TokenKind};

    const HEAD: Rule = Rule::Delimited(DelimitedRule::GenericArrowHead);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn only_a_positive_decision_spends_child_depth() {
        for (mode, text) in [
            (Mode::Ts, "async <T>"),
            (Mode::Ts, "<>"),
            (Mode::Tsx, "<T>"),
            (Mode::Tsx, "<T extends/>"),
            (Mode::Tsx, "<T extends={x}>"),
        ] {
            let mut s = Parser::empty(mode);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(1), HEAD),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
        for (mode, text) in [
            (Mode::Ts, "<T>"),
            (Mode::Tsx, "<T,>"),
            (Mode::Tsx, "<T = U>"),
            (Mode::Tsx, "<T extends {}>"),
        ] {
            let mut s = Parser::empty(mode);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(1), HEAD),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
    }

    #[test]
    fn a_standalone_head_forwards_the_list_and_records_the_angles_once() {
        for (mode, text, trailing, tokens) in [
            (Mode::Ts, "  <T>(x)=>x", false, 3),
            (Mode::Tsx, "  <T,>(x)=>x", true, 4),
            (Mode::Tsx, "  <const T,>(x)=>x", true, 5),
        ] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Delimited(span, list)) =
                probe_incremental(text.as_bytes(), &mut s, request(16), HEAD)
            else {
                panic!("expected generic arrow head")
            };
            let close = text.find('>').unwrap();
            assert_eq!((span.start, span.stop), (2, close + 1));
            assert_eq!((list.span.start, list.span.stop), (3, close));
            assert_eq!(list.values.len(), 1);
            assert_eq!(list.trailing_comma, trailing);
            assert_eq!(s.log.checkpoint(), tokens);
            assert!(matches!(s.log.token(0).unwrap().goal, Goal::Normal));
            let right = s.log.token(tokens - 1).unwrap();
            assert!(matches!(right.kind, TokenKind::Greater));
            assert!(matches!(right.goal, Goal::TypeDelimiter));
        }
    }

    #[test]
    fn the_probe_preserves_context_and_propagates_scanner_and_list_errors() {
        let mut s = Parser::empty(Mode::Tsx);
        let mut q = request(1);
        q.context.yield_context = true;
        assert!(matches!(
            probe_incremental(b"<yield,>", &mut s, q, HEAD),
            Err(StageError::Parse(ParseError::Miss))
        ));
        for text in ["< /*", "<T extends /*"] {
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, q, HEAD),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset }
                ))) if offset == text.len()
            ));
        }
        assert_eq!(s.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"<T, ]", &mut s, request(16), HEAD),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 4 }))
        ));
    }
}
