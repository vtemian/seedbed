use crate::{
    LexError, LexIssue, Token, TokenKind, pack_token, read_character, scan_initial, source_prefix,
};
use alloc::vec::Vec;

fn stream_token(
    src: &[u8],
    header: (usize, usize),
    pos: usize,
) -> Result<(TokenKind, usize), LexError> {
    if pos < header.0 {
        return Ok((TokenKind::Bom, header.0));
    }
    if pos < header.1 {
        return Ok((TokenKind::Shebang, header.1));
    }
    if let Some(token) = scan_initial(src, pos)? {
        return Ok(token);
    }
    if let Ok(Some((_, stop))) = read_character(src, pos) {
        return Err(LexError {
            issue: LexIssue::Unsupported,
            start: pos,
            stop,
        });
    }
    Err(LexError {
        issue: LexIssue::InvalidUtf8,
        start: pos,
        stop: pos + 1,
    })
}

pub fn tokenize_initial(src: &[u8], limit: usize) -> Result<Vec<Token>, LexError> {
    let Ok(_) = u32::try_from(src.len()) else {
        return Err(LexError {
            issue: LexIssue::SourceTooLong,
            start: 0,
            stop: src.len(),
        });
    };
    let header = match source_prefix(src) {
        Ok(prefix) => prefix,
        Err(start) => {
            return Err(LexError {
                issue: LexIssue::InvalidUtf8,
                start,
                stop: start + 1,
            });
        }
    };
    let mut tokens = Vec::new();
    let mut pos = 0;
    let max_tokens = usize::MAX / 32;
    let mut remaining = if limit < max_tokens {
        limit
    } else {
        max_tokens
    };
    loop {
        if remaining == 0 {
            return Err(LexError {
                issue: LexIssue::TokenLimit,
                start: pos,
                stop: pos,
            });
        }
        let (kind, stop) = stream_token(src, header, pos)?;
        let Some(token) = pack_token(kind, stop) else {
            return Err(LexError {
                issue: LexIssue::SourceTooLong,
                start: 0,
                stop: src.len(),
            });
        };
        tokens.push(token);
        if pos == src.len() {
            return Ok(tokens);
        }
        pos = stop;
        remaining -= 1;
    }
}

#[cfg(test)]
mod tests {
    use super::{LexError, LexIssue, Token, TokenKind, Vec, tokenize_initial};
    use crate::{CommentStyle, token_span};

    fn collect(src: &[u8], limit: usize) -> Vec<Token> {
        let Ok(tokens) = tokenize_initial(src, limit) else {
            panic!("expected tokens");
        };
        tokens
    }

    #[test]
    fn lossless_function_and_all_smaller_budgets() {
        let src = "\u{feff}#!λ\r\n///π\nfn main() {/**/}\r\n".as_bytes();
        let parts = [
            "\u{feff}", "#!λ\r\n", "///π", "\n", "fn", " ", "main", "(", ")", " ", "{", "/**/",
            "}", "\r\n", "",
        ];
        let tokens = collect(src, parts.len());
        assert_eq!(tokens.len(), parts.len());
        assert!(matches!(tokens[0].kind, TokenKind::Bom));
        assert!(matches!(tokens[1].kind, TokenKind::Shebang));
        assert!(matches!(
            tokens[2].kind,
            TokenKind::Line(CommentStyle::Outer)
        ));
        let mut start = 0;
        for (i, part) in parts.iter().enumerate() {
            let stop = start + part.len();
            let range = (u32::try_from(start).unwrap(), u32::try_from(stop).unwrap());
            assert_eq!(token_span(&tokens, i), Some(range));
            assert_eq!(&src[start..stop], part.as_bytes());
            assert_eq!(matches!(tokens[i].kind, TokenKind::Eof), part.is_empty());
            let Err(err) = tokenize_initial(src, i) else {
                panic!("expected exhaustion");
            };
            assert!(matches!(err.issue, LexIssue::TokenLimit));
            assert_eq!((err.start, err.stop), (start, start));
            start = stop;
        }
        assert_eq!(start, src.len());
    }

    #[test]
    fn eof_and_long_streams() {
        for src in [b"".as_slice(), b"fn main() {}", b"#!"] {
            let ts = collect(src, usize::MAX);
            assert!(matches!(ts.last().unwrap().kind, TokenKind::Eof));
            assert_eq!(usize::try_from(ts.last().unwrap().stop).unwrap(), src.len());
        }
        let ts = collect(&[b'('; 8192], 8193);
        assert_eq!(ts.len(), 8193);
        assert_eq!(token_span(&ts, 8192), Some((8192, 8192)));
    }

    fn error(src: &[u8], limit: usize, range: (usize, usize)) -> LexIssue {
        let Err(LexError { issue, start, stop }) = tokenize_initial(src, limit) else {
            panic!("expected error");
        };
        assert_eq!((start, stop), range);
        issue
    }

    #[test]
    fn validation_and_first_failure() {
        assert!(matches!(error(b"/*\xff", 0, (2, 3)), LexIssue::InvalidUtf8));
        assert!(matches!(error(b"fn /*", 2, (3, 3)), LexIssue::TokenLimit));
        assert!(matches!(
            error(b"fn /*", 3, (3, 5)),
            LexIssue::Unterminated(CommentStyle::Ordinary)
        ));
        assert!(matches!(error(b"///\r\r\n@", 1, (3, 4)), LexIssue::BareCr));
        assert!(matches!(
            error("fn λ/*".as_bytes(), 3, (3, 5)),
            LexIssue::Unsupported
        ));
        assert!(matches!(error(b"\0/*", 1, (0, 1)), LexIssue::Unsupported));
    }
}
