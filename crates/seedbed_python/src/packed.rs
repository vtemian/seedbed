use alloc::vec::Vec;

use crate::parser::action::widen;
use crate::text::TextRange;
use crate::token::{Token, TokenKind};

#[derive(Clone, Copy)]
struct TokenRow {
    kind: TokenKind,
    start: u32,
    end: u32,
}

pub struct PackedTokens {
    rows: Vec<TokenRow>,
    wide: Vec<Token>,
}

fn narrow(token: Token) -> Option<TokenRow> {
    let Ok(start) = u32::try_from(token.range.start) else {
        return None;
    };
    let Ok(end) = u32::try_from(token.range.end) else {
        return None;
    };
    Some(TokenRow {
        kind: token.kind,
        start,
        end,
    })
}

impl PackedTokens {
    pub(crate) fn empty(capacity: usize, compact: bool) -> Self {
        if compact {
            Self {
                rows: Vec::with_capacity(capacity),
                wide: Vec::new(),
            }
        } else {
            Self {
                rows: Vec::new(),
                wide: Vec::with_capacity(capacity),
            }
        }
    }

    #[must_use]
    pub fn from_tokens(tokens: &[Token]) -> Self {
        let mut buffer = Self::empty(tokens.len(), true);
        let mut index = 0;
        while index < tokens.len() {
            buffer.push(tokens[index], true);
            index += 1;
        }
        buffer
    }

    pub(crate) fn push(&mut self, token: Token, compact: bool) {
        if compact
            && self.wide.is_empty()
            && let Some(row) = narrow(token)
        {
            self.rows.push(row);
            return;
        }
        self.wide.push(token);
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.rows.len() + self.wide.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[must_use]
    pub fn get(&self, index: usize) -> Option<Token> {
        if index < self.rows.len() {
            let row = self.rows[index];
            return Some(Token {
                kind: row.kind,
                range: TextRange {
                    start: widen(row.start),
                    end: widen(row.end),
                },
            });
        }
        let offset = index - self.rows.len();
        if offset < self.wide.len() {
            Some(self.wide[offset])
        } else {
            None
        }
    }

    #[must_use]
    pub fn into_tokens(self) -> Vec<Token> {
        if self.rows.is_empty() {
            return self.wide;
        }
        let mut tokens = Vec::with_capacity(self.len());
        while let Some(token) = self.get(tokens.len()) {
            tokens.push(token);
        }
        tokens
    }
}

#[cfg(test)]
mod tests {
    use super::{PackedTokens, TextRange, Token, TokenKind, TokenRow};
    use crate::{tokenize, tokenize_packed};

    fn round_trip(tokens: &[Token], rows: usize) {
        let packed = PackedTokens::from_tokens(tokens);
        assert_eq!(packed.rows.len(), rows);
        assert_eq!(packed.wide.len(), tokens.len() - rows);
        assert_eq!(packed.len(), tokens.len());
        assert_eq!(packed.is_empty(), tokens.is_empty());
        for (index, token) in tokens.iter().enumerate() {
            let read = packed.get(index).unwrap();
            assert!(read.kind == token.kind);
            assert_eq!(read.range.start, token.range.start);
            assert_eq!(read.range.end, token.range.end);
        }
        assert!(packed.get(tokens.len()).is_none());
        assert!(packed.get(usize::MAX).is_none());
        let restored = packed.into_tokens();
        assert_eq!(restored.len(), tokens.len());
        for (read, token) in restored.iter().zip(tokens) {
            assert!(read.kind == token.kind);
            assert_eq!(read.range.start, token.range.start);
            assert_eq!(read.range.end, token.range.end);
        }
    }

    #[test]
    fn twelve_byte_rows_preserve_trivia_and_empty_ranges() {
        assert_eq!(size_of::<TokenRow>(), 12);
        round_trip(&[], 0);
        let source = b"\xef\xbb\xbfif x:\n    y = (\n        1 # note\n    )";
        let Ok(tokens) = tokenize(source) else {
            panic!("lex error");
        };
        round_trip(&tokens, tokens.len());
        let Ok(direct) = tokenize_packed(source) else {
            panic!("packed lex error");
        };
        assert_eq!(direct.rows.len(), tokens.len());
        assert_eq!(direct.wide.capacity(), 0);
    }

    fn name(start: usize, end: usize) -> Token {
        Token {
            kind: TokenKind::Name,
            range: TextRange { start, end },
        }
    }

    #[test]
    fn full_width_output_returns_the_original_allocation() {
        let mut buffer = PackedTokens::empty(3, false);
        assert_eq!(buffer.rows.capacity(), 0);
        assert!(buffer.wide.capacity() >= 3);
        let original = buffer.wide.as_ptr();
        buffer.push(name(0, 1), false);
        buffer.push(name(usize::MAX, 1), false);
        buffer.push(name(3, 5), false);
        assert_eq!(buffer.rows.capacity(), 0);
        let tokens = buffer.into_tokens();
        assert_eq!(tokens.as_ptr(), original);
        assert_eq!(tokens.len(), 3);
        assert_eq!(tokens[1].range.start, usize::MAX);
        assert_eq!(tokens[2].range.end, 5);
    }

    #[test]
    fn switching_to_full_width_keeps_all_later_tokens_in_order() {
        let mut buffer = PackedTokens::empty(3, true);
        assert!(buffer.rows.capacity() >= 3);
        assert_eq!(buffer.wide.capacity(), 0);
        buffer.push(name(0, 1), true);
        buffer.push(name(2, 3), false);
        buffer.push(name(4, 5), true);
        assert_eq!(buffer.rows.len(), 1);
        assert_eq!(buffer.wide.len(), 2);
        let tokens = buffer.into_tokens();
        assert_eq!(tokens.len(), 3);
        for (i, start) in [0, 2, 4].into_iter().enumerate() {
            assert_eq!(tokens[i].range.start, start);
            assert_eq!(tokens[i].range.end, start + 1);
        }
    }

    #[test]
    fn either_endpoint_starts_a_lossless_wide_suffix() {
        let last = super::widen(u32::MAX);
        let reversed = name(last, 0);
        round_trip(&[reversed, name(0, last), name(last, last)], 3);
        if let Some(first) = last.checked_add(1) {
            for exceptional in [name(first, 0), name(0, first), name(usize::MAX, usize::MAX)] {
                round_trip(&[exceptional, reversed], 0);
                round_trip(&[reversed, exceptional, name(1, 2), exceptional], 1);
            }
        }
    }
}
