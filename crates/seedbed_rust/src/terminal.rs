use crate::{LexError, Token, TokenKind, next_significant, spells, token_span};

pub struct Span {
    pub start: u32,
    pub stop: u32,
}

pub enum InitialTerminal {
    KeywordFn,
    NameMain,
    OpenParen,
    CloseParen,
    OpenBrace,
    CloseBrace,
    Eof,
}

pub enum InitialError {
    Lexical(LexError),
    Expected(InitialTerminal, Span),
    InvalidStream,
}

fn accepts_initial(src: &[u8], kind: &TokenKind, span: &Span, want: &InitialTerminal) -> bool {
    match want {
        InitialTerminal::KeywordFn => {
            matches!(kind, TokenKind::Word) && spells(src, span.start, span.stop, b"fn")
        }
        InitialTerminal::NameMain => {
            matches!(kind, TokenKind::Word) && spells(src, span.start, span.stop, b"main")
        }
        InitialTerminal::OpenParen => matches!(kind, TokenKind::OpenParen),
        InitialTerminal::CloseParen => matches!(kind, TokenKind::CloseParen),
        InitialTerminal::OpenBrace => matches!(kind, TokenKind::OpenBrace),
        InitialTerminal::CloseBrace => matches!(kind, TokenKind::CloseBrace),
        InitialTerminal::Eof => matches!(kind, TokenKind::Eof),
    }
}

pub fn demand_initial(
    src: &[u8],
    tokens: &[Token],
    pos: usize,
    want: InitialTerminal,
) -> Result<(Span, usize), InitialError> {
    let i = next_significant(tokens, pos);
    let Some((start, stop)) = token_span(tokens, i) else {
        return Err(InitialError::InvalidStream);
    };
    let span = Span { start, stop };
    if accepts_initial(src, &tokens[i].kind, &span, &want) {
        Ok((span, i + 1))
    } else {
        Err(InitialError::Expected(want, span))
    }
}

#[cfg(test)]
mod tests {
    use super::InitialError::{Expected, InvalidStream};
    use super::InitialTerminal::{
        CloseBrace, CloseParen, Eof, KeywordFn, NameMain, OpenBrace, OpenParen,
    };
    use super::{Span, Token, TokenKind, demand_initial};
    use crate::tokenize_initial;

    #[test]
    fn consume_one_visible_token() {
        let src = b" fn/**/main ( ) { } ";
        let Ok(tokens) = tokenize_initial(src, 14) else {
            panic!("expected tokens");
        };
        let mut pos = 0;
        for (want, lo, hi, next) in [
            (KeywordFn, 1, 3, 2),
            (NameMain, 7, 11, 4),
            (OpenParen, 12, 13, 6),
            (CloseParen, 14, 15, 8),
            (OpenBrace, 16, 17, 10),
            (CloseBrace, 18, 19, 12),
            (Eof, 20, 20, 14),
        ] {
            let Ok((span, end)) = demand_initial(src, &tokens, pos, want) else {
                panic!("expected a match");
            };
            assert_eq!((span.start, span.stop, end), (lo, hi, next));
            pos = end;
        }
        assert!(matches!(
            demand_initial(src, &tokens, pos, Eof),
            Err(InvalidStream)
        ));
    }

    #[test]
    fn wrong_spelling_kind_or_stream() {
        let src = b"fnx [ ///x";
        let Ok(ts) = tokenize_initial(src, 6) else {
            panic!("expected tokens");
        };
        assert!(matches!(
            demand_initial(src, &ts, 0, KeywordFn),
            Err(Expected(KeywordFn, Span { start: 0, stop: 3 }))
        ));
        assert!(matches!(
            demand_initial(src, &ts, 1, OpenParen),
            Err(Expected(OpenParen, Span { start: 4, stop: 5 }))
        ));
        assert!(matches!(
            demand_initial(src, &ts, 3, Eof),
            Err(Expected(Eof, Span { start: 6, stop: 10 }))
        ));
        let bad = [
            Token {
                kind: TokenKind::Whitespace,
                stop: 5,
            },
            Token {
                kind: TokenKind::Word,
                stop: 2,
            },
        ];
        assert!(matches!(
            demand_initial(src, &bad, 0, NameMain),
            Err(InvalidStream)
        ));
        assert!(matches!(
            demand_initial(src, &ts, usize::MAX, Eof),
            Err(InvalidStream)
        ));
    }
}
