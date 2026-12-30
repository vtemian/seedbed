use crate::CommentStyle;

pub enum TokenKind {
    Bom,
    Shebang,
    Whitespace,
    Line(CommentStyle),
    Block(CommentStyle),
    Word,
    OpenParen,
    CloseParen,
    OpenBracket,
    CloseBracket,
    OpenBrace,
    CloseBrace,
    Eof,
}

pub struct Token {
    pub kind: TokenKind,
    pub stop: u32,
}

pub enum LexIssue {
    BareCr,
    Unterminated(CommentStyle),
    InvalidUtf8,
    Unsupported,
    SourceTooLong,
    TokenLimit,
}

pub struct LexError {
    pub issue: LexIssue,
    pub start: usize,
    pub stop: usize,
}

#[must_use]
pub fn pack_token(kind: TokenKind, stop: usize) -> Option<Token> {
    let Ok(stop) = u32::try_from(stop) else {
        return None;
    };
    Some(Token { kind, stop })
}

#[must_use]
pub fn token_span(tokens: &[Token], index: usize) -> Option<(u32, u32)> {
    if index >= tokens.len() {
        return None;
    }
    let start = if index == 0 {
        0
    } else {
        tokens[index - 1].stop
    };
    let stop = tokens[index].stop;
    if start > stop {
        return None;
    }
    Some((start, stop))
}

#[cfg(test)]
mod tests {
    use super::{CommentStyle, Token, TokenKind, pack_token, token_span};

    #[test]
    fn compact_offsets() {
        assert_eq!(size_of::<Token>(), 8);
        let doc = pack_token(TokenKind::Line(CommentStyle::Inner), 42).unwrap();
        assert!(matches!(doc.kind, TokenKind::Line(CommentStyle::Inner)));
        assert_eq!(doc.stop, 42);
        let limit = pack_token(TokenKind::Eof, 4_294_967_295).unwrap();
        assert_eq!(limit.stop, u32::MAX);
        #[cfg(target_pointer_width = "64")]
        {
            assert!(pack_token(TokenKind::Word, 4_294_967_296).is_none());
            assert!(pack_token(TokenKind::Eof, usize::MAX).is_none());
        }
    }

    #[test]
    fn original_ranges_from_ends() {
        let src = "\u{feff}#!λ\r\nfn main() {/**/}".as_bytes();
        let entries = [
            (TokenKind::Bom, 3),
            (TokenKind::Shebang, 9),
            (TokenKind::Word, 11),
            (TokenKind::Whitespace, 12),
            (TokenKind::Word, 16),
            (TokenKind::OpenParen, 17),
            (TokenKind::CloseParen, 18),
            (TokenKind::Whitespace, 19),
            (TokenKind::OpenBrace, 20),
            (TokenKind::Block(CommentStyle::Ordinary), 24),
            (TokenKind::CloseBrace, 25),
            (TokenKind::Eof, 25),
        ];
        let tokens = entries.map(|(kind, stop)| pack_token(kind, stop).unwrap());
        let pieces = [
            "\u{feff}", "#!λ\r\n", "fn", " ", "main", "(", ")", " ", "{", "/**/", "}", "",
        ];
        assert_eq!(tokens.len(), pieces.len());
        for (i, piece) in pieces.iter().enumerate() {
            let (start, stop) = token_span(&tokens, i).unwrap();
            let bytes = usize::try_from(start).unwrap()..usize::try_from(stop).unwrap();
            assert_eq!(&src[bytes], piece.as_bytes());
        }
        assert_eq!(token_span(&tokens, 11), Some((25, 25)));
        assert_eq!(token_span(&tokens, tokens.len()), None);
        assert_eq!(token_span(&tokens, usize::MAX), None);
        assert_eq!(token_span(&[], 0), None);
        let reversed = [4, 3].map(|i| pack_token(TokenKind::Word, i).unwrap());
        assert_eq!(token_span(&reversed, 1), None);
    }
}
