#[derive(Clone, Copy)]
pub enum LexError {
    InvalidPosition { offset: usize },
    InvalidUtf8 { offset: usize },
    UnexpectedByte { offset: usize },
    UnterminatedComment { offset: usize },
    UnterminatedRegex { offset: usize },
    LeadingZero { offset: usize },
    MisplacedHashbang { offset: usize },
    ConflictMarker { offset: usize },
    UnexpectedEndOfText { offset: usize },
    UnterminatedUnicodeEscape { offset: usize },
    NumericSeparator { offset: usize },
    ConsecutiveNumericSeparators { offset: usize },
    DigitExpected { offset: usize },
    BinaryDigitExpected { offset: usize },
    OctalDigitExpected { offset: usize },
    HexDigitExpected { offset: usize },
    LegacyOctal { offset: usize },
    IdentifierAfterNumber { offset: usize },
    BigintExponent { offset: usize },
    BigintFraction { offset: usize },
    UnterminatedString { offset: usize },
    UnicodeOutOfRange { offset: usize },
    LegacyOctalEscape { offset: usize },
    NonOctalDecimalEscape { offset: usize },
    UnterminatedTemplate { offset: usize },
    UnexpectedJsxRightBrace { offset: usize },
    UnexpectedJsxGreater { offset: usize },
    NonTextFile,
}

#[derive(Clone, Copy)]
pub enum ParseError {
    Miss,
    Lexical(LexError),
    SyntaxError { offset: usize },
    Exhausted,
    TooLarge,
}

pub fn cut<T>(result: Result<T, ParseError>, offset: usize) -> Result<T, ParseError> {
    if matches!(result, Err(ParseError::Miss)) {
        Err(ParseError::SyntaxError { offset })
    } else {
        result
    }
}

#[cfg(test)]
mod tests {
    use super::LexError::UnterminatedComment;
    use super::ParseError::{Exhausted, Lexical, SyntaxError, TooLarge};
    use super::cut;
    use crate::{Mode, Parser};

    #[test]
    fn cut_keeps_a_hit_and_reports_a_miss_before_trivia() {
        let src = b"name /* comment */ 1";
        let mut parser = Parser::empty(Mode::Ts);
        let Ok(name) = cut(parser.ident(src, 0), 0) else {
            panic!("expected an identifier");
        };
        assert_eq!((name.span.start, name.span.stop), (0, 4));
        let pos = name.span.stop;
        let result = cut(parser.ident(src, pos), pos);
        assert!(matches!(result, Err(SyntaxError { offset: 4 })));
        assert_eq!(parser.log.checkpoint(), 1);
    }

    #[test]
    fn cut_preserves_existing_errors_and_offsets() {
        let mut parser = Parser::empty(Mode::Tsx);
        let lexical = cut(parser.ident(b"x /*", 1), 1);
        assert!(matches!(
            lexical,
            Err(Lexical(UnterminatedComment { offset: 4 }))
        ));
        let syntax = cut::<()>(Err(SyntaxError { offset: 7 }), 2);
        assert!(matches!(syntax, Err(SyntaxError { offset: 7 })));
        assert!(matches!(cut::<()>(Err(Exhausted), 2), Err(Exhausted)));
        assert!(matches!(cut::<()>(Err(TooLarge), 2), Err(TooLarge)));
    }
}
