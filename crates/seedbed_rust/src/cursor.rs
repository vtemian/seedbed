use crate::{CommentStyle, Token, TokenKind};

fn significant(kind: &TokenKind) -> bool {
    match kind {
        TokenKind::Bom
        | TokenKind::Shebang
        | TokenKind::Whitespace
        | TokenKind::Line(CommentStyle::Ordinary)
        | TokenKind::Block(CommentStyle::Ordinary) => false,
        TokenKind::Line(CommentStyle::Inner | CommentStyle::Outer)
        | TokenKind::Block(CommentStyle::Inner | CommentStyle::Outer)
        | TokenKind::Word
        | TokenKind::OpenParen
        | TokenKind::CloseParen
        | TokenKind::OpenBracket
        | TokenKind::CloseBracket
        | TokenKind::OpenBrace
        | TokenKind::CloseBrace
        | TokenKind::Eof => true,
    }
}

#[must_use]
pub fn next_significant(tokens: &[Token], mut pos: usize) -> usize {
    while pos < tokens.len() {
        if significant(&tokens[pos].kind) {
            break;
        }
        pos += 1;
    }
    pos
}

#[cfg(test)]
mod tests {
    use super::{TokenKind, next_significant};
    use crate::{CommentStyle, Token, tokenize_initial};

    #[test]
    fn document_markers_and_delimiters_stay_visible() {
        let src = "\u{feff}#!bin\n \t//x\n/*y*/\n//!π\n///z\n/*!a*//**b*/fn()[]{} ".as_bytes();
        let Ok(tokens) = tokenize_initial(src, usize::MAX) else {
            panic!("expected tokens");
        };
        let visible = [7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21];
        assert_eq!(tokens.len(), 22);
        for i in 0..tokens.len() {
            let j = next_significant(&tokens, i);
            assert_eq!(j, visible[visible.partition_point(|&n| n < i)]);
        }
        assert!(matches!(
            tokens[7].kind,
            TokenKind::Line(CommentStyle::Inner)
        ));
        assert!(matches!(tokens[21].kind, TokenKind::Eof));
    }

    #[test]
    fn empty_exhausted_and_past_end() {
        let trivia = [Token {
            kind: TokenKind::Whitespace,
            stop: 3,
        }];
        assert_eq!(next_significant(&trivia, 0), 1);
        assert_eq!(next_significant(&trivia, 1), 1);
        assert_eq!(next_significant(&trivia, usize::MAX), usize::MAX);
        assert_eq!(next_significant(&[], 0), 0);
        let Ok(tokens) = tokenize_initial(&b"/**/".repeat(8192), 8193) else {
            panic!("expected tokens");
        };
        assert_eq!(next_significant(&tokens, 0), 8192);
        assert_eq!(next_significant(&tokens, 8192), 8192);
    }
}
