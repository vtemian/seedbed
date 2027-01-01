use crate::{LexError, TokenKind, ascii_word_end, scan_trivia};

fn delimiter(byte: u8) -> Option<TokenKind> {
    match byte {
        b'(' => Some(TokenKind::OpenParen),
        b')' => Some(TokenKind::CloseParen),
        b'[' => Some(TokenKind::OpenBracket),
        b']' => Some(TokenKind::CloseBracket),
        b'{' => Some(TokenKind::OpenBrace),
        b'}' => Some(TokenKind::CloseBrace),
        _ => None,
    }
}

pub fn scan_initial(src: &[u8], pos: usize) -> Result<Option<(TokenKind, usize)>, LexError> {
    if pos >= src.len() {
        if pos == src.len() {
            return Ok(Some((TokenKind::Eof, pos)));
        }
        return Ok(None);
    }
    if let Some(kind) = delimiter(src[pos]) {
        return Ok(Some((kind, pos + 1)));
    }
    let stop = ascii_word_end(src, pos);
    if stop == pos {
        scan_trivia(src, pos)
    } else {
        Ok(Some((TokenKind::Word, stop)))
    }
}

#[cfg(test)]
mod tests {
    use super::TokenKind::{
        Block, CloseBrace, CloseBracket, CloseParen, Eof, Line, OpenBrace, OpenBracket, OpenParen,
        Whitespace, Word,
    };
    use super::{LexError, delimiter, scan_initial};
    use crate::CommentStyle::{Inner, Ordinary};
    use crate::LexIssue::{BareCr, Unterminated};

    #[test]
    fn six_delimiters() {
        for byte in u8::MIN..=u8::MAX {
            let pair = [0, byte];
            let result = scan_initial(&pair, 1);
            match byte {
                b'(' => assert!(matches!(result, Ok(Some((OpenParen, 2))))),
                b')' => assert!(matches!(result, Ok(Some((CloseParen, 2))))),
                b'[' => assert!(matches!(result, Ok(Some((OpenBracket, 2))))),
                b']' => assert!(matches!(result, Ok(Some((CloseBracket, 2))))),
                b'{' => assert!(matches!(result, Ok(Some((OpenBrace, 2))))),
                b'}' => assert!(matches!(result, Ok(Some((CloseBrace, 2))))),
                _ => assert!(delimiter(byte).is_none()),
            }
        }
    }

    #[test]
    fn function_tokens_through_eof() {
        let src = b"//x\nfn main() {/**/}\r\n";
        assert!(matches!(
            scan_initial(src, 0),
            Ok(Some((Line(Ordinary), 3)))
        ));
        assert!(matches!(scan_initial(src, 3), Ok(Some((Whitespace, 4)))));
        assert!(matches!(scan_initial(src, 4), Ok(Some((Word, 6)))));
        assert!(matches!(scan_initial(src, 6), Ok(Some((Whitespace, 7)))));
        assert!(matches!(scan_initial(src, 7), Ok(Some((Word, 11)))));
        assert!(matches!(scan_initial(src, 11), Ok(Some((OpenParen, 12)))));
        assert!(matches!(scan_initial(src, 12), Ok(Some((CloseParen, 13)))));
        assert!(matches!(scan_initial(src, 13), Ok(Some((Whitespace, 14)))));
        assert!(matches!(scan_initial(src, 14), Ok(Some((OpenBrace, 15)))));
        assert!(matches!(
            scan_initial(src, 15),
            Ok(Some((Block(Ordinary), 19)))
        ));
        assert!(matches!(scan_initial(src, 19), Ok(Some((CloseBrace, 20)))));
        assert!(matches!(scan_initial(src, 20), Ok(Some((Whitespace, 22)))));
        assert!(matches!(scan_initial(src, 22), Ok(Some((Eof, 22)))));
    }

    #[test]
    fn misses_and_comment_errors() {
        assert!(matches!(scan_initial(b"", 0), Ok(Some((Eof, 0)))));
        assert!(matches!(scan_initial(b"", 1), Ok(None)));
        assert!(matches!(scan_initial(b"a", usize::MAX), Ok(None)));
        for text in ["\0", "7", ";", "/", "λ", "@"] {
            assert!(matches!(scan_initial(text.as_bytes(), 0), Ok(None)));
        }
        let doc = scan_initial(b"fn//!\r", 2);
        assert!(matches!(
            doc,
            Err(LexError {
                issue: BareCr,
                start: 5,
                stop: 6
            })
        ));
        let block = scan_initial(b"fn/*!", 2);
        assert!(matches!(
            block,
            Err(LexError {
                issue: Unterminated(Inner),
                start: 2,
                stop: 5
            })
        ));
    }
}
